#!/usr/bin/env python3
"""Minimal import policy for the two-layer Lean tree.

v2.1: with a single branch (Foundations) the cross-branch DAG is documented but
not enforced yet.  Enforced now:
  * no module may import `Q1.All` except `Q1.All` itself;
  * a branch entry `Q1/<Branch>.lean` may import only `Q1.<Branch>.…`.

`--self-test` plants a `Q1.Foundations` -> `Q1.All` import and requires it to fail.
"""

from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

IMPORT_RE = re.compile(r"^\s*import\s+([\w.]+)", re.M)
BRANCHES = {"Foundations", "DEC", "MinOrder", "FibreGeometry", "Kronecker"}


def check(root: Path):
    files = sorted(root.rglob("*.lean"))
    bad = []
    for p in files:
        rel = p.relative_to(root).as_posix()
        parts = rel.split("/")
        entry = parts[0][:-5] if parts[0].endswith(".lean") else None
        for mod in IMPORT_RE.findall(p.read_text(encoding="utf-8", errors="replace")):
            if not mod.startswith("Q1."):
                continue
            if mod == "Q1.All" and rel != "All.lean":
                bad.append((rel, mod, "only Q1.All may import Q1.All"))
            elif entry in BRANCHES and not (mod == f"Q1.{entry}" or mod.startswith(f"Q1.{entry}.")):
                bad.append((rel, mod, f"branch entry may only import Q1.{entry}"))
    return files, bad


def self_test(root: Path) -> bool:
    probe = root / "Foundations" / "_ProbeViolation.lean"
    probe.parent.mkdir(parents=True, exist_ok=True)
    probe.write_text("import Q1.All\n", encoding="utf-8", newline="\n")
    try:
        _, bad = check(root)
        return any("_ProbeViolation" in f for f, _, _ in bad)
    finally:
        probe.unlink()


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--lean", default="lean")
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args()
    root = Path(args.lean) / "Q1"
    if not root.exists():
        print(f"no such tree: {root}")
        return 2
    if args.self_test:
        ok = self_test(root)
        print("self-test (non-All -> Q1.All must be caught):", "PASS" if ok else "FAIL")
        if not ok:
            return 1
    files, bad = check(root)
    print(f"lean files: {len(files)}  violations: {len(bad)}")
    for f, m, why in bad:
        print(f"  {f}: imports {m} ({why})")
    return 0 if not bad else 1


if __name__ == "__main__":
    sys.exit(main())
