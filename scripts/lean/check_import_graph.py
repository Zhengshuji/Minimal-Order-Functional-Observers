#!/usr/bin/env python3
"""Import-graph policy for the two-layer Lean tree (spec v2).

Layers:
  result folder  Q1/<Branch>/R<doc-number>_<Name>/...   (one per document)
  branch entry   Q1/<Branch>.lean  and  Q1/<Branch>/Main.lean
  integration    Q1/All.lean

Allowed cross-branch imports follow the mathematical DAG:
  Compression -> DEC -> MinOrder
  Compression -> FibreGeometry
  Compression -> Kronecker
  Compression -> DirectFind
and no other edges (notably MinOrder -/-> Kronecker, Kronecker -/-> MinOrder).

Exit 0 iff no violation. `--self-test` plants a forbidden MinOrder -> Kronecker
import and requires the checker to catch it.
"""

from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

IMPORT_RE = re.compile(r"^\s*import\s+([\w.]+)", re.M)

DEPS = {
    "Compression": set(),
    "DEC": {"Compression"},
    "MinOrder": {"Compression", "DEC"},
    "FibreGeometry": {"Compression"},
    "Kronecker": {"Compression"},
    "DirectFind": {"Compression"},
}


def branch_of(rel: str) -> tuple[str, bool]:
    """Return (branch, is_all) for a path relative to lean/Q1."""
    parts = rel.split("/")
    if parts[0] == "All.lean":
        return "All", True
    first = parts[0]
    if first.endswith(".lean"):
        return first[:-5], False
    return first, False


def allowed(src: str, mod: str) -> bool:
    if not mod.startswith("Q1."):
        return True  # Mathlib etc.
    if src == "All":
        # All may import branch entries and branch ClaimsCheck only.
        return mod.count(".") <= 2
    parts = mod.split(".")
    tgt = parts[1]
    if tgt not in DEPS:
        return False
    return tgt == src or tgt in DEPS[src]


def check(root: Path):
    files = sorted(root.rglob("*.lean"))
    bad = []
    for p in files:
        rel = p.relative_to(root).as_posix()
        src, _ = branch_of(rel)
        for mod in IMPORT_RE.findall(p.read_text(encoding="utf-8", errors="replace")):
            if not allowed(src, mod):
                bad.append((rel, src, mod))
    return files, bad


def self_test(root: Path) -> bool:
    probe = root / "MinOrder" / "_ProbeViolation.lean"
    probe.parent.mkdir(parents=True, exist_ok=True)
    probe.write_text("import Q1.Kronecker.Main\n", encoding="utf-8", newline="\n")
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
        print("self-test (MinOrder -> Kronecker must be caught):", "PASS" if ok else "FAIL")
        if not ok:
            return 1
    files, bad = check(root)
    print(f"lean files: {len(files)}  violations: {len(bad)}")
    for f, s, m in bad:
        print(f"  {f} [{s}] imports {m}")
    return 0 if not bad else 1


if __name__ == "__main__":
    sys.exit(main())
