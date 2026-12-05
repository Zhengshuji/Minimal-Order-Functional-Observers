#!/usr/bin/env python3
"""Inventory of the Lean trees used by the this project (source-only, no build).

Produces:
  audit/LEAN_FILE_INVENTORY.csv
  audit/LEAN_DECLARATION_INDEX.csv
  audit/LEAN_IMPORT_GRAPH.md
"""

from __future__ import annotations

import argparse
import csv
import re
from collections import Counter, defaultdict
from pathlib import Path

DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+|partial\s+)*"
    r"(theorem|lemma|def|abbrev|structure|class|instance|inductive)\s+"
    r"([A-Za-z_][\w'.]*)"
)
IMPORT_RE = re.compile(r"^\s*import\s+([\w.]+)")
NS_RE = re.compile(r"^\s*namespace\s+([\w.]+)")


def strip_comments(s: str) -> str:
    out = []
    i, n, depth = 0, len(s), 0
    while i < n:
        if s.startswith("/-", i):
            depth += 1
            i += 2
            continue
        if depth > 0:
            if s.startswith("-/", i):
                depth -= 1
                i += 2
                continue
            out.append("\n" if s[i] == "\n" else " ")
            i += 1
            continue
        if s.startswith("--", i):
            j = s.find("\n", i)
            i = n if j < 0 else j
            continue
        out.append(s[i])
        i += 1
    return "".join(out)


def statement_of(lines: list[str], start: int) -> str:
    buf = []
    depth = 0
    for line in lines[start:start + 40]:
        for ch in line:
            if ch in "([{":
                depth += 1
            elif ch in ")]}":
                depth -= 1
        buf.append(line.strip())
        joined = " ".join(buf)
        if depth == 0 and (":=" in joined or re.search(r"\bwhere\b", joined)):
            break
    text = re.sub(r"\s+", " ", " ".join(buf)).strip()
    return text[:400]


def scan(root: Path, tree: str, mod_prefix: str):
    files, decls = [], []
    for p in sorted(root.rglob("*.lean")):
        rel = p.relative_to(root).as_posix()
        raw = p.read_text(encoding="utf-8", errors="replace")
        code = strip_comments(raw)
        lines = raw.split("\n")
        imports = []
        for l in lines:
            m = IMPORT_RE.match(l)
            if m:
                imports.append(m.group(1))
        ns = ""
        for l in lines:
            m = NS_RE.match(l)
            if m:
                ns = m.group(1)
                break
        for idx, line in enumerate(code.split("\n")):
            m = DECL_RE.match(line)
            if not m:
                continue
            decls.append({
                "tree": tree,
                "file": rel,
                "line": idx + 1,
                "kind": m.group(1),
                "name": m.group(2),
                "namespace": ns,
                "statement": statement_of(lines, idx),
            })
        files.append({
            "tree": tree,
            "module": mod_prefix + "." + rel[:-5].replace("/", "."),
            "file": rel,
            "loc": len(lines),
            "decls": sum(1 for l in code.split("\n") if DECL_RE.match(l)),
            "imports": len(imports),
            "sorry": len(re.findall(r"\bsorry\b", code)),
            "admit": len(re.findall(r"\badmit\b", code)),
            "axiom": len(re.findall(r"^\s*axiom\s+\w+", code, re.M)),
            "namespaces": ns,
            "imports_list": ";".join(imports),
        })
    return files, decls


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--paper", required=True, help="directory containing Q1Paper/")
    ap.add_argument("--kron", required=True, help="directory containing Pinned*.lean")
    ap.add_argument("--out", default="audit")
    args = ap.parse_args()

    files, decls = [], []
    f1, d1 = scan(Path(args.paper) / "Q1Paper", "Q1Paper", "Q1Paper")
    f2, d2 = scan(Path(args.kron), "Kronecker", "MyProof")
    files, decls = f1 + f2, d1 + d2

    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)

    with (out / "LEAN_FILE_INVENTORY.csv").open("w", encoding="utf-8", newline="") as f:
        w = csv.DictWriter(f, fieldnames=["tree", "module", "file", "loc", "decls", "imports", "sorry", "admit", "axiom", "namespaces", "imports_list"])
        w.writeheader()
        w.writerows(files)

    with (out / "LEAN_DECLARATION_INDEX.csv").open("w", encoding="utf-8", newline="") as f:
        w = csv.DictWriter(f, fieldnames=["tree", "file", "line", "kind", "name", "namespace", "statement"])
        w.writeheader()
        w.writerows(decls)

    nodes = {f["module"]: f for f in files}
    edges = defaultdict(list)
    indeg = Counter()
    for f in files:
        for mod in f["imports_list"].split(";"):
            if mod and mod in nodes:
                edges[f["module"]].append(mod)
                indeg[mod] += 1

    color, cycles, on_stack = {}, [], set()

    def dfs(u):
        color[u] = 1
        on_stack.add(u)
        for v in edges.get(u, []):
            if color.get(v, 0) == 0:
                dfs(v)
            elif v in on_stack:
                cycles.append((u, v))
        on_stack.discard(u)
        color[u] = 2

    for u in list(nodes):
        if color.get(u, 0) == 0:
            dfs(u)

    lines = ["# Lean 导入图（PR-0）", ""]
    lines.append("只统计**本树内部**的 import；Mathlib 等外部依赖不计入图。")
    lines.append("")
    lines.append(f"- 文件数：{len(files)}")
    lines.append(f"- 声明数：{len(decls)}")
    lines.append(f"- 内部 import 边数：{sum(len(v) for v in edges.values())}")
    lines.append(f"- 环数：{len(cycles)}")
    lines.append("")
    lines.append("## 入度最高的模块")
    lines.append("")
    lines.append("| 模块 | 入度 |")
    lines.append("|---|---|")
    for m, d in indeg.most_common(15):
        lines.append(f"| `{m}` | {d} |")
    lines.append("")
    lines.append("## 环")
    if cycles:
        for c in cycles[:10]:
            lines.append("- " + " → ".join(f"`{x}`" for x in c))
    else:
        lines.append("未发现环。")
    lines.append("")
    (out / "LEAN_IMPORT_GRAPH.md").write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")

    print(f"files={len(files)} decls={len(decls)} edges={sum(len(v) for v in edges.values())} cycles={len(cycles)}")
    print("sorry/admit/axiom:", sum(f["sorry"] for f in files), sum(f["admit"] for f in files), sum(f["axiom"] for f in files))


if __name__ == "__main__":
    main()
