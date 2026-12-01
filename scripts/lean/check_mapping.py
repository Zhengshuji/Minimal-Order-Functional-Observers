#!/usr/bin/env python3
"""Check that Lean module paths mentioned in result docs exist in lean/Q1.

Every `Q1.X.Y...` token in a doc's §7 (证明状态与证据) must map to a real
`lean/Q1/X/Y....lean` file.  This keeps the doc↔Lean mapping honest without
duplicating a full declaration index.

Exit 0 iff every referenced module exists.
"""

from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

MOD_RE = re.compile(r"`(Q1\.[A-Za-z0-9_.]+)`")


def resolve(root: Path, mod: str) -> bool:
    """A module token may name a file or a result folder (with Main.lean)."""
    parts = mod.split(".")
    base = root / "Q1" / Path(*parts[1:])
    if base.with_suffix(".lean").exists():
        return True
    return base.is_dir() and any(base.glob("*.lean"))


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--docs", default="docs/成果")
    ap.add_argument("--lean", default="lean")
    args = ap.parse_args()
    docs = Path(args.docs)
    lean = Path(args.lean)
    bad = []
    checked = 0
    for md in sorted(docs.rglob("*.md")):
        text = md.read_text(encoding="utf-8")
        if "## 7. 证明状态与证据" not in text:
            continue
        for mod in sorted(set(MOD_RE.findall(text))):
            checked += 1
            if not resolve(lean, mod):
                bad.append((md.relative_to(docs), mod))
    print(f"module references checked: {checked}  missing: {len(bad)}")
    for md, mod in bad:
        print(f"  {md}: {mod}")
    return 0 if not bad else 1


if __name__ == "__main__":
    sys.exit(main())
