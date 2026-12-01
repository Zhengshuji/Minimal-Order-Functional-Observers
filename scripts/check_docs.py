#!/usr/bin/env python3
"""Self-check for the docs tree.

Checks, without any Lean/Mathlib dependency:
  1. every relative Markdown link resolves to an existing file;
  2. every file under docs/成果/ starts with its number, and the filename
     prefix equals the number in the title;
  3. every such document has the six required sections;
  4. every document number appears in docs/命题登记表.md and docs/数学依赖图.md.

Exit code 0 iff no error was found.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DOCS = ROOT / "docs"
RESULTS = DOCS / "成果"
SECTIONS = ["## 一、", "## 二、", "## 三、", "## 四、", "## 五、", "## 六、"]

LINK_RE = re.compile(r"\]\(([^)\s]+)\)")
NUM_RE = re.compile(r"^(\d{2}\.\d{2}\.\d{2})_")


def iter_markdown(base: Path):
    return sorted(p for p in base.rglob("*.md") if ".git" not in p.parts)


def check_links(errors: list[str]) -> int:
    count = 0
    for md in iter_markdown(ROOT):
        text = md.read_text(encoding="utf-8")
        for target in LINK_RE.findall(text):
            if target.startswith(("http://", "https://", "#", "mailto:")):
                continue
            clean = target.split("#", 1)[0]
            if not clean:
                continue
            resolved = (md.parent / clean).resolve()
            if not resolved.exists():
                errors.append(f"[link] {md.relative_to(ROOT)} -> {target}")
            count += 1
    return count


def check_documents(errors: list[str]) -> list[str]:
    ids: list[str] = []
    for md in sorted(RESULTS.glob("*.md")):
        m = NUM_RE.match(md.name)
        if not m:
            errors.append(f"[name] {md.name}: does not start with NN.MM.KK_")
            continue
        doc_id = m.group(1)
        ids.append(doc_id)
        text = md.read_text(encoding="utf-8")
        first = text.splitlines()[0] if text else ""
        if not first.startswith(f"# {doc_id} "):
            errors.append(f"[title] {md.name}: first line is not '# {doc_id} ...'")
        for sec in SECTIONS:
            if sec not in text:
                errors.append(f"[section] {md.name}: missing '{sec}'")
    return ids


def check_coverage(ids: list[str], errors: list[str]) -> None:
    for name in ("命题登记表.md", "数学依赖图.md"):
        path = DOCS / name
        if not path.exists():
            errors.append(f"[coverage] missing docs/{name}")
            continue
        text = path.read_text(encoding="utf-8")
        for doc_id in ids:
            if doc_id not in text:
                errors.append(f"[coverage] {doc_id} absent from docs/{name}")


def check_dependency_table(errors: list[str]) -> int:
    """The 前驱 table and the Mermaid graph must describe the same edges."""
    path = DOCS / "数学依赖图.md"
    if not path.exists():
        return 0
    text = path.read_text(encoding="utf-8")

    nodes = dict(re.findall(r'(\w+)\["(\d{2}\.\d{2}\.\d{2})', text))
    graph = set()
    for a, b in re.findall(r"(\w+) --> (\w+)", text):
        if a in nodes and b in nodes:
            graph.add((nodes[b], nodes[a]))  # (doc, predecessor)

    table = set()
    for line in re.findall(r"^\| (\d{2}\.\d{2}\.\d{2}) \| (.+?) \|$", text, re.M):
        doc, cell = line
        for pred in re.findall(r"\d{2}\.\d{2}\.\d{2}", cell):
            table.add((doc, pred))

    for doc, pred in sorted(table - graph):
        errors.append(f"[deps] table says {doc} needs {pred}, graph has no edge")
    for doc, pred in sorted(graph - table):
        errors.append(f"[deps] graph has {pred} -> {doc}, table omits it")
    return len(table)


def main() -> int:
    errors: list[str] = []
    links = check_links(errors)
    ids = check_documents(errors)
    check_coverage(ids, errors)
    edges = check_dependency_table(errors)

    print(f"documents: {len(ids)}")
    print(f"relative links checked: {links}")
    print(f"dependency-table rows checked: {edges}")
    if errors:
        print(f"ERRORS: {len(errors)}")
        for e in errors:
            print("  " + e)
        return 1
    print("OK: 0 errors")
    return 0


if __name__ == "__main__":
    sys.exit(main())
