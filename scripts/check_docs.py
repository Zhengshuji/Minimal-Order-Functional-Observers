#!/usr/bin/env python3
"""Self-check for the atomic results tree.

Checks:
  1. every relative Markdown link resolves;
  2. docs/成果 is flat: only 索引.md and NN.YY.ZZ_name.md;
  3. each result has a unique id, title "# <id> <name>", sections 1..8 in order;
  4. metadata 成果编号 matches the id and 直接依赖 parses;
  5. Y is the longest-path level: Y=0 iff no deps, else 1+max(dep Y);
  6. 索引.md lists every id and its Mermaid edges equal the dependency table;
  7. no duplicate ids.

Exit 0 iff no error.
"""
import pathlib, re, sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
DOCS = ROOT / "docs"
RES = DOCS / "成果"
ID = r"\d{2}\.\d{2}\.\d{2}"
NAME_RE = re.compile(rf"^({ID})_.+\.md$")
LINK_RE = re.compile(r"\]\(([^)\s]+)\)")
SECTIONS = [f"## {i}." for i in range(1, 9)]

errors = []

def md_files(base):
    return [p for p in base.rglob("*.md") if ".git" not in p.parts]

def check_links():
    n = 0
    for md in md_files(ROOT):
        if "lean" in md.parts or "node_modules" in md.parts:
            continue
        text = md.read_text(encoding="utf-8")
        for t in LINK_RE.findall(text):
            if t.startswith(("http://", "https://", "#", "mailto:")):
                continue
            clean = t.split("#", 1)[0]
            if not clean:
                continue
            if not (md.parent / clean).resolve().exists():
                errors.append(f"[link] {md.relative_to(ROOT)} -> {t}")
            n += 1
    return n

def results():
    out = {}
    for p in sorted(RES.glob("*.md")):
        if p.name == "索引.md":
            continue
        m = NAME_RE.match(p.name)
        if not m:
            errors.append(f"[flat] {p.name}: not NN.YY.ZZ_name.md")
            continue
        did = m.group(1)
        if did in out:
            errors.append(f"[dup] id {did} repeated")
        out[did] = p
    return out

def parse(p, did):
    lines = p.read_text(encoding="utf-8").split("\n")
    if not lines or not lines[0].startswith(f"# {did} "):
        errors.append(f"[title] {p.name}: first line must be '# {did} ...'")
    text = "\n".join(lines)
    pos = -1
    for s in SECTIONS:
        j = text.find(s)
        if j < 0:
            errors.append(f"[section] {p.name}: missing {s}")
        elif j < pos:
            errors.append(f"[section] {p.name}: {s} out of order")
        else:
            pos = j
    m = re.search(r"- 成果编号：(\d{2}\.\d{2}\.\d{2})", text)
    if not m or m.group(1) != did:
        errors.append(f"[meta] {p.name}: 成果编号 mismatch")
    m = re.search(r"- 直接依赖：(.+)", text)
    deps = []
    if m:
        cell = m.group(1).strip()
        deps = re.findall(ID, cell)
    return deps

def main():
    links = check_links()
    res = results()
    deps_map = {}
    for did, p in res.items():
        deps_map[did] = parse(p, did)

    # Y consistency
    for did, deps in deps_map.items():
        y = int(did.split(".")[1])
        for d in deps:
            if d not in deps_map:
                errors.append(f"[dep] {did} -> missing {d}")
        dy = [int(d.split(".")[1]) for d in deps if d in deps_map]
        want = 0 if not deps else 1 + max(dy)
        if y != want:
            errors.append(f"[Y] {did}: Y={y}, expected {want}")

    idx = RES / "索引.md"
    if not idx.exists():
        errors.append("[index] missing 索引.md")
    else:
        it = idx.read_text(encoding="utf-8")
        for did in deps_map:
            if f"[{did}](" not in it:
                errors.append(f"[index] {did} missing from table")
        graph = set()
        for a, b in re.findall(r"R(\d{6}) --> R(\d{6})", it):
            fa = f"{a[:2]}.{a[2:4]}.{a[4:]}"; fb = f"{b[:2]}.{b[2:4]}.{b[4:]}"
            graph.add((fa, fb))  # dep -> result
        table = {(d, did) for did, ds in deps_map.items() for d in ds}
        for e in sorted(table - graph):
            errors.append(f"[dag] missing edge {e[0]} -> {e[1]}")
        for e in sorted(graph - table):
            errors.append(f"[dag] extra edge {e[0]} -> {e[1]}")

    print(f"results: {len(res)}")
    print(f"links: {links}")
    if errors:
        print(f"ERRORS: {len(errors)}")
        for e in errors[:40]:
            print("  " + e)
        return 1
    print("OK: 0 errors")
    return 0

if __name__ == "__main__":
    sys.exit(main())
