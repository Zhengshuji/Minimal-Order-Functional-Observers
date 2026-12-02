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


def main() -> int:
    root = Path(".")
    res = root / "docs/成果"
    lean = root / "lean/Q1"
    errors = []
    if not res.is_dir():
        print("missing docs/成果")
        return 1
    for sec in sorted(p for p in res.iterdir() if p.is_dir() and p.name.startswith("Section")):
        m = re.match(r"Section(\d{2})_", sec.name)
        if not m:
            errors.append(f"[name] {sec.name}")
            continue
        sec_num = m.group(1)
        sec_ids = []
        sec_readme = sec / "README.md"
        sec_text = sec_readme.read_text(encoding="utf-8") if sec_readme.exists() else ""
        for sub in sorted(p for p in sec.iterdir() if p.is_dir()):
            sm = re.match(r"Subsection(\d{2})_", sub.name)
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
                        folder = lean / sec.name / sub.name
                        hit = list(folder.glob(f"R{a}_{b}_{c}_*")) if folder.is_dir() else []
                        if not hit:
                            errors.append(f"[lean] {rid} claims formalized but no R{a}_{b}_{c}_* in {folder}")
    if errors:
        print(f"structure errors: {len(errors)}")
        for e in errors[:40]:
            print("  " + e)
        return 1
    print("structure: OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
