#!/usr/bin/env python3
"""Structural consistency checks for the Section/Subsection/Result doc tree.

Checks:
  * result id prefix matches its Section and Subsection directory numbers;
  * Section README lists every result id of that Section;
  * Subsection README lists every result id of that Subsection;
  * for results whose 3.2 table claims 已形式化, the Lean result folder exists.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

ID_RE = re.compile(r"^(\d{2})\.(\d{2})\.(\d{2})_")



def _lean_dir(lean: Path, sec_num: str, sub_num: str) -> str:
    secs = [p for p in lean.iterdir() if p.is_dir() and p.name.startswith(f"Section{sec_num}_")]
    if not secs:
        return f"Section{sec_num}_missing"
    subs = [p for p in secs[0].iterdir() if p.is_dir() and p.name.startswith(f"Subsection{sub_num}_")]
    if not subs:
        return f"{secs[0].name}/Subsection{sub_num}_missing"
    return f"{secs[0].name}/{subs[0].name}"

def main() -> int:
    root = Path(".")
    res = root / "docs/成果"
    lean = root / "lean/Q1"
    errors = []
    if not res.is_dir():
        print("missing docs/成果")
        return 1
    for sec in sorted(p for p in res.iterdir() if p.is_dir() and re.match(r"^\d{2}_", p.name)):
        m = re.match(r"(\d{2})_", sec.name)
        if not m:
            errors.append(f"[name] {sec.name}")
            continue
        sec_num = m.group(1)
        sec_ids = []
        sec_readme = sec / "README.md"
        sec_text = sec_readme.read_text(encoding="utf-8") if sec_readme.exists() else ""
        for sub in sorted(p for p in sec.iterdir() if p.is_dir()):
            sm = re.match(r"\d{2}\.(\d{2})_", sub.name)
            if not sm:
                errors.append(f"[name] {sec.name}/{sub.name}")
                continue
            sub_num = sm.group(1)
            sub_text = (sub / "README.md").read_text(encoding="utf-8") if (sub / "README.md").exists() else ""
            for doc in sorted(sub.glob("*.md")):
                if doc.name == "README.md":
                    continue
                dm = ID_RE.match(doc.name)
                if not dm:
                    errors.append(f"[name] {sub.name}/{doc.name}")
                    continue
                a, b, c = dm.groups()
                rid = f"{a}.{b}.{c}"
                sec_ids.append(rid)
                if a != sec_num:
                    errors.append(f"[place] {rid} in Section{sec_num}")
                if b != sub_num:
                    errors.append(f"[place] {rid} in Subsection{sub_num}")
                if rid not in sec_text:
                    errors.append(f"[readme] {rid} missing from {sec.name}/README.md")
                if rid not in sub_text:
                    errors.append(f"[readme] {rid} missing from {sub.name}/README.md")
                text = doc.read_text(encoding="utf-8")
                if "### 3.2" in text:
                    part = text.split("### 3.2", 1)[1].split("## ", 1)[0]
                    if "已形式化" in part or "部分形式化" in part:
                        folder = lean / _lean_dir(lean, sec_num, sub_num)
                        hit = list(folder.glob(f"R{a}_{b}_{c}_*")) if folder.is_dir() else []
                        if not hit:
                            errors.append(f"[lean] {rid} claims formalized but no R{a}_{b}_{c}_* in {folder}")
    # README 必须包含统一的章节/要素
    sec_need = ["## 主要内容", "## 符号约定", "## Subsection 摘要", "## 与其他 Section 的关系"]
    sub_need = ["## 接口", "- Subsection Tools", "- Lean 入口"]
    for sec in sorted(p for p in res.iterdir() if p.is_dir() and re.match(r"^\d{2}_", p.name)):
        rp = sec / "README.md"
        if not rp.exists():
            errors.append(f"[readme] {sec.name}/README.md missing")
            continue
        rt = rp.read_text(encoding="utf-8")
        for h in sec_need:
            if h not in rt:
                errors.append(f"[readme] {sec.name}/README.md lacks {h}")
        for sub in sorted(p for p in sec.iterdir() if p.is_dir()):
            sp = sub / "README.md"
            if not sp.exists():
                errors.append(f"[readme] {sec.name}/{sub.name}/README.md missing")
                continue
            st = sp.read_text(encoding="utf-8")
            for h in sub_need:
                if h not in st:
                    errors.append(f"[readme] {sec.name}/{sub.name}/README.md lacks {h}")

    # README 声明的接口必须能在 Lean 文件中找到声明
    decl_re_cache = {}
    def has_decl(name, sec_dir):
        for lp in sec_dir.rglob("*.lean"):
            txt = lp.read_text(encoding="utf-8", errors="ignore")
            if re.search(r"(?:^|\s)(?:def|lemma|theorem|abbrev|structure|inductive|class|instance|noncomputable\s+def|namespace)\s+" + re.escape(name) + r"\b", txt):
                return True
        return False
    idpat = re.compile(r"^[A-Za-z_][A-Za-z0-9_'.]*$")
    for sec in sorted(p for p in res.iterdir() if p.is_dir() and re.match(r"^\d{2}_", p.name)):
        for sub in sorted(p for p in sec.iterdir() if p.is_dir()):
            rp = sub / "README.md"
            if not rp.exists():
                continue
            rtxt = rp.read_text(encoding="utf-8")
            for line in rtxt.splitlines():
                if not line.startswith("|") or "---" in line or "核心接口" in line:
                    continue
                cells = [c.strip() for c in line.strip("|").split("|")]
                if len(cells) < 3:
                    continue
                for name in re.findall(r"`([^`]+)`", cells[1]):
                    if not idpat.match(name):
                        continue
                    if name.startswith("R") and re.match(r"R\d{2}_\d{2}_\d{2}_", name):
                        continue
                    if any((lean / sec.name).rglob(name + ".lean")) or any(lean.rglob(name + ".lean")):
                        continue
                    if not has_decl(name, lean):
                        errors.append(f"[iface] {sec.name}/{sub.name}: {name} not found in Lean")

    if errors:
        print(f"structure errors: {len(errors)}")
        for e in errors[:40]:
            print("  " + e)
        return 1
    print("structure: OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
