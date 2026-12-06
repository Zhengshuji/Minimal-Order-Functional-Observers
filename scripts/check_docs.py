#!/usr/bin/env python3
"""Self-check for the atomic results tree (2026-12 scheme).

X.YY.ZZ: X direction, YY topic subclass, ZZ permanent number. Dependency level L is
metadata only. Lean is NOT part of the result files.
"""
import pathlib, re, sys
from urllib.parse import unquote

ROOT = pathlib.Path(__file__).resolve().parents[1]
DOCS = ROOT / "docs"
RES = DOCS / "成果"
ID = r"\d{2}\.\d{2}\.\d{2}"
NAME_RE = re.compile(rf"^({ID})_.+\.md$")
LINK_RE = re.compile(r"\]\(([^)\s]+)\)")
TITLES = ["## 1. 成果信息", "## 2. 问题设置与假设", "## 3. 核心陈述", "## 4. 证明",
          "## 5. 推论与边界", "## 6. 成果关系", "## 7. 证明状态与证据", "## 8. 历史与修订记录"]

TITLES_NEW = ["## 1. 概述", "## 2. 核心陈述", "## 3. 证明", "## 4. 边界", "## 5. 关系"]
STATUS = {"proved", "conditional", "candidate", "conjecture", "refuted", "open"}
errors = []

def md_files(base):
    return [p for p in base.rglob("*.md") if ".git" not in p.parts]

def slug(h):
    s = h.strip().lower()
    s = re.sub(r"[^\w\u4e00-\u9fff\s-]", "", s)
    return re.sub(r"\s+", "-", s)

def check_links():
    n = 0
    for md in md_files(ROOT):
        if "lean" in md.parts:
            continue
        text = md.read_text(encoding="utf-8")
        heads = {slug(l.lstrip("#").strip()) for l in text.split("\n") if l.startswith("#")}
        for t in LINK_RE.findall(text):
            if t.startswith(("http://", "https://", "mailto:")):
                continue
            target, _, frag = t.partition("#")
            if not target and not frag:
                continue
            path = (md.parent / unquote(target)).resolve() if target else md
            if target and not path.exists():
                errors.append(f"[link] {md.relative_to(ROOT)} -> {t}")
            elif frag and path == md and slug(frag) not in heads:
                errors.append(f"[anchor] {md.relative_to(ROOT)} -> #{frag}")
            n += 1
    return n

def check_text_paths():
    n = 0
    for md in md_files(DOCS):
        text = md.read_text(encoding="utf-8")
        for m in re.finditer(r"`([\w./-]+\.(?:md|json|csv|py|sh))`", text):
            rel = m.group(1)
            if not rel.startswith(("docs/", "audit/", ".github/")) and rel != "README.md":
                continue
            n += 1
            if not (ROOT / rel).exists() and not (md.parent / rel).exists():
                errors.append(f"[path] {md.relative_to(ROOT)}: `{rel}`")
    return n

BRANCHES = ["Foundations", "DEC", "MinOrder", "FibreGeometry", "Kronecker"]

def check_layout():
    """成果/索引.md + 三位树：XX_名称 / XX.YY_名称 / XX.YY.ZZ_名称.md。"""
    for p in RES.iterdir():
        if p.is_file():
            if p.name not in ("索引.md", "Agent.md"):
                errors.append(f"[layout] stray file {p.name}")
            continue
        if not re.match(r"^\d{2}_", p.name):
            errors.append(f"[layout] unknown top dir {p.name}")
            continue
        for q in p.rglob("*"):
            rel = q.relative_to(RES)
            if q.is_dir():
                if not re.match(r"^\d{2}\.\d{2}_", q.name):
                    errors.append(f"[layout] nested dir {rel}")
                continue
            if q.name == "README.md" or NAME_RE.match(q.name):
                continue
            errors.append(f"[layout] {rel}")

def parse_result(p, did):
    lines = p.read_text(encoding="utf-8").split("\n")
    if not lines or not lines[0].startswith(f"# {did} "):
        errors.append(f"[title] {p.name}")
    text = "\n".join(lines)
    new_schema = ("## 1. 概述" in text) or ("## 1. 证明状态" in text)
    if new_schema:
        first = "## 1. 概述" if "## 1. 概述" in text else "## 1. 证明状态"
        titles = [first] + TITLES_NEW[1:]
    else:
        titles = TITLES
    pos = -1
    for s in titles:
        j = text.find(s)
        if j < 0:
            errors.append(f"[section] {p.name}: missing {s}")
        elif j < pos:
            errors.append(f"[section] {p.name}: out of order {s}")
        else:
            pos = j
    if new_schema:
        if "### 3.2 Lean" not in text:
            errors.append(f"[section] {p.name}: missing 3.2 Lean 形式化验证")
        for bad in ("## 7. 证明状态与证据", "## 8. 历史与修订记录", "## 9. 形式化审计"):
            if bad in text:
                errors.append(f"[lean] {p.name}: 数学文档不得包含 {bad}")
    elif "## 7. Lean" in text:
        errors.append(f"[lean] {p.name}: Lean section must not appear")
    if new_schema:
        for req in ("### 5.1 前驱关系", "### 5.2 后继关系"):
            if req not in text:
                errors.append(f"[section] {p.name}: missing {req}")
        sec = text.split("### 5.1 前驱关系", 1)[1].split("###", 1)[0] if "### 5.1 前驱关系" in text else ""
        deps = sorted(set(re.findall(ID, sec)))
        return deps, -1
    def field(k):
        m = re.search(rf"- {k}：(.+)", text)
        return m.group(1).strip() if m else ""
    if field("成果编号") != did:
        errors.append(f"[meta] {p.name}: 成果编号")
    if field("数学状态") not in STATUS:
        errors.append(f"[status] {p.name}: {field('数学状态')!r}")
    if not field("所属模型"):
        errors.append(f"[model] {p.name}: empty")
    d = field("直接证明依赖")
    return ([] if d == "无" else re.findall(ID, d)), int(re.match(r"(\d+)", field("依赖层级")).group(1))

def main():
    links = check_links(); paths = check_text_paths(); check_layout()
    res = {}
    for d in sorted(RES.iterdir()):
        if not d.is_dir():
            continue
        if not re.match(r"^\d{2}_", d.name):
            continue
        for p in sorted(d.rglob("*.md")):
            m = NAME_RE.match(p.name)
            if not m:
                continue
            did = m.group(1)
            if did in res:
                errors.append(f"[dup] {did}")
            res[did] = (p,) + parse_result(p, did)

    it = (RES / "索引.md").read_text(encoding="utf-8") if (RES / "索引.md").exists() else ""
    if not it:
        errors.append("[index] missing")
    table = {}
    for m in re.finditer(r"^\| (\d{2}\.\d{2}\.\d{2}) \| .*? \| .*? \| (.*?) \| \[文档\]\([^)]+\) \|$", it, re.M):
        table[m.group(1)] = (-1, re.findall(ID, m.group(2)) if m.group(2) != "—" else [])

    graph = set()
    for a, b in re.findall(r"R(\d{6}) --> R(\d{6})", it):
        graph.add((f"{a[:2]}.{a[2:4]}.{a[4:]}", f"{b[:2]}.{b[2:4]}.{b[4:]}"))

    for did, (p, deps, L) in res.items():
        if did not in table:
            errors.append(f"[index] {did} missing")
            continue
        tL, tdeps = table[did]
        if L >= 0 and tL != L:
            errors.append(f"[L] {did}: file {L} != table {tL}")
        if sorted(deps) != sorted(tdeps):
            errors.append(f"[deps] {did}: file {deps} != table {tdeps}")
        for d in deps:
            if d not in res:
                errors.append(f"[dep] {did} -> {d} missing")
            if (d, did) not in graph:
                errors.append(f"[dag] missing {d} -> {did}")
    for d, did in graph:
        if did in res and d not in res[did][1]:
            errors.append(f"[dag] extra {d} -> {did}")

    def lvl(n, stack=()):
        if n in stack:
            errors.append(f"[cycle] {n}")
            return 0
        deps = res.get(n, (None, [], 0))[1]
        return 0 if not deps else 1 + max(lvl(d, stack + (n,)) for d in deps)
    for did, (p, deps, L) in res.items():
        if L >= 0 and lvl(did) != L:
            errors.append(f"[L] {did}: declared {L}, computed {lvl(did)}")

    print(f"results: {len(res)}  links: {links}  text-paths: {paths}")
    if errors:
        print(f"ERRORS: {len(errors)}")
        for e in errors[:40]:
            print("  " + e)
        return 1
    print("OK: 0 errors")
    return 0

if __name__ == "__main__":
    sys.exit(main())
