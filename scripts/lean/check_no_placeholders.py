#!/usr/bin/env python3
"""Reject `sorry`, `admit` and `axiom` in the formal Lean tree.

Research/ is allowed to carry unfinished work, but must say so; this script
still reports it separately. Exit 0 iff formal areas are clean.
"""

from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

SORRY = re.compile(r"\bsorry\b")
ADMIT = re.compile(r"\badmit\b")
AXIOM = re.compile(r"^\s*axiom\s+\w+", re.M)


def strip_comments(s: str) -> str:
    out, i, n, depth = [], 0, len(s), 0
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


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--lean", default="lean")
    args = ap.parse_args()
    root = Path(args.lean) / "Q1"
    if not root.exists():
        print(f"no such tree: {root}")
        return 2
    formal_bad, research_bad = [], []
    for p in sorted(root.rglob("*.lean")):
        rel = p.relative_to(root.parent).as_posix()
        code = strip_comments(p.read_text(encoding="utf-8", errors="replace"))
        hits = (len(SORRY.findall(code)), len(ADMIT.findall(code)), len(AXIOM.findall(code)))
        if any(hits):
            (research_bad if "/Research/" in rel else formal_bad).append((rel, hits))
    print(f"formal files with sorry/admit/axiom: {len(formal_bad)}")
    for rel, h in formal_bad:
        print(f"  {rel}: sorry={h[0]} admit={h[1]} axiom={h[2]}")
    print(f"research files with sorry/admit/axiom: {len(research_bad)}")
    for rel, h in research_bad:
        print(f"  {rel}: sorry={h[0]} admit={h[1]} axiom={h[2]}")
    return 0 if not formal_bad else 1


if __name__ == "__main__":
    sys.exit(main())
