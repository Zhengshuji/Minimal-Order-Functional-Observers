#!/usr/bin/env python3
"""Check that Lean module paths mentioned in result docs exist in lean/Q1.

Scan inline module names throughout numbered results. Use --all-docs for history.
"""

from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

MOD_RE = re.compile(r"`(Q1\.[A-Za-z0-9_.]+)`")


def resolve(root: Path, mod: str) -> bool:
    parts = mod.split(".")
    base = root / "Q1" / Path(*parts[1:])
    if base.with_suffix(".lean").exists():
        return True
    if base.is_dir() and any(base.glob("*.lean")):
        return True
    # A qualified declaration can also be written inline in the paper.
    src = base.parent.with_suffix(".lean")
    return src.is_file() and bool(re.search(
        rf"(?m)^(?:noncomputable )?(?:def|theorem|lemma|structure|abbrev) {re.escape(base.name)}\b",
        src.read_text(encoding="utf-8")))


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--docs", default="docs/成果")
    ap.add_argument("--lean", default="lean")
    ap.add_argument("--all-docs", action="store_true")
    args = ap.parse_args()
    docs = Path(args.docs)
    lean = Path(args.lean)
    bad = []
    checked = 0
    paths = docs.rglob("*.md") if args.all_docs else docs.glob("[0-9][0-9]_*/[0-9]*/??.??.??_*.md")
    for md in sorted(paths):
        sec = md.read_text(encoding="utf-8")
        for mod in sorted(set(MOD_RE.findall(sec))):
            if "..." in mod or mod.endswith(".lean"):
                continue
            checked += 1
            if not resolve(lean, mod):
                bad.append((md.relative_to(docs), mod))
    print(f"module references checked: {checked}  missing: {len(bad)}")
    for md, mod in bad:
        print(f"  {md}: {mod}")
    return 0 if not bad else 1


if __name__ == "__main__":
    sys.exit(main())
