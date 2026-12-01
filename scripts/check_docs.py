#!/usr/bin/env python3
"""Self-check for the atomic results tree.

Checks:
  1. links resolve; anchors resolve against headings (GitHub-style slug);
  2. docs/成果 is flat: only 索引.md and NN.YY.ZZ_name.md, no subdirectories;
  3. each result: unique id, title, sections 1..8 in order, metadata 成果编号;
  4. three-way dependency agreement: file metadata, index table, Mermaid edges;
  5. Y = 0 if no deps else 1 + max(dep Y);
  6. backticked file paths (e.g. `audit/x.json`) exist;
  7. no duplicate ids.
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
    return [p for p in base.rglob("*.md") if ".git" not in p.parts and "lean" not in p.parts]

def slug(h):
    s = h.strip().lower()
    s = re.sub(r"[^\w\u4e00-\u9fff\s-]", "", s)
    s = re.sub(r"\s+", "-", s)
    return s

def check_links():
    n = 0
    for md in md_files(ROOT):
        text = md.read_text(encoding="utf-8")
        heads = {slug(l.lstrip("#").strip()) for l in text.split("\n") if l.startswith("#")}
        for t in LINK_RE.findall(text):
            if t.startswith(("http://", "https://", "mailto:")):
                continue
            target, _, frag = t.partition("#")
            if not target and not frag:
                continue
            path = (md.parent / target).resolve() if target else md
            if target and not path.exists():
                errors.append(f"[link] {md.relative_to(ROOT)} -> {t}")
            elif frag and slug(frag) not in heads and path == md:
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
            cand = ROOT / rel
            cand2 = md.parent / rel
            n += 1
            if not cand.exists() and not cand2.exists():
                errors.append(f"[path] {md.relative_to(ROOT)}: `{rel}` not found")
    return n

def check_flat():
    for p in RES.iterdir():
        if p.is_dir():
            errors.append(f"[flat] subdirectory {p.name}")
        elif p.suffix == ".md":
            if p.name != "索引.md" and not NAME_RE.match(p.name):
                errors.append(f"[flat] {p.name}: not NN.YY.ZZ_name.md")

def parse_result(p, did):
    lines = p.read_text(encoding="utf-8").split("\n")
    if not lines or not lines[0].startswith(f"# {did} "):
        errors.append(f"[title] {p.name}")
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
    return re.findall(ID, m.group(1)) if m else []

def main():
    links = check_links()
    paths = check_text_paths()
    check_flat()

    res = {}
    for p in sorted(RES.glob("*.md")):
        if p.name == "索引.md":
            continue
        m = NAME_RE.match(p.name)
        if not m:
            continue
        did = m.group(1)
        if did in res:
            errors.append(f"[dup] {did}")
        res[did] = (p, parse_result(p, did))

    # index table
    idx = RES / "索引.md"
    table = {}
    if not idx.exists():
        errors.append("[index] missing")
        it = ""
    else:
        it = idx.read_text(encoding="utf-8")
        for m in re.finditer(r"^\| \[(\d{2}\.\d{2}\.\d{2})\]\(([^)]+)\) \| (.+?) \| (.+?) \| (\d{2}) \| (\d+) \| (.*?) \| .*? \|$", it, re.M):
            did = m.group(1)
            table[did] = re.findall(ID, m.group(7))

    graph = set()
    for a, b in re.findall(r"R(\d{6}) --> R(\d{6})", it):
        fa = f"{a[:2]}.{a[2:4]}.{a[4:]}"; fb = f"{b[:2]}.{b[2:4]}.{b[4:]}"
        graph.add((fa, fb))

    for did, (p, deps) in res.items():
        if did not in table:
            errors.append(f"[index] {did} missing from table")
            continue
        if sorted(deps) != sorted(table[did]):
            errors.append(f"[deps] {did}: metadata {deps} != table {table[did]}")
        for d in deps:
            if (d, did) not in graph:
                errors.append(f"[dag] missing edge {d} -> {did}")
    for d, did in graph:
        if did in res and d not in res.get(did, (None, []))[1]:
            errors.append(f"[dag] extra edge {d} -> {did}")

    for did, (p, deps) in res.items():
        y = int(did.split(".")[1])
        for d in deps:
            if d not in res:
                errors.append(f"[dep] {did} -> missing {d}")
        dy = [int(d.split(".")[1]) for d in deps if d in res]
        want = 0 if not deps else 1 + max(dy)
        if y != want:
            errors.append(f"[Y] {did}: Y={y}, expected {want}")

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
