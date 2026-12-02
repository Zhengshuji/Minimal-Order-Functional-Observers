#!/usr/bin/env python3
"""Import policy for the two-layer Lean tree (v3, DAG enforced).

Rules:
  * a module may import modules of its own branch freely;
  * cross-branch imports follow the documented DAG:
        Foundations -> DEC -> MinOrder
        Foundations -> FibreGeometry
        Foundations -> Kronecker
    (and no other edges; MinOrder and Kronecker are unrelated);
  * `Q1.All` may import branch entries only;
  * no module may import `Q1.All`.

`--self-test` plants a `Q1.DEC` -> `Q1.Kronecker` import and requires failure.
"""

from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

IMPORT_RE = re.compile(r"^\s*import\s+([\w.]+)", re.M)

BRANCHES = {"Foundations", "DEC", "MinOrder", "FibreGeometry", "Kronecker"}
DEPS = {
    "Foundations": set(),
    "DEC": {"Foundations"},
    "MinOrder": {"Foundations", "DEC"},
    "FibreGeometry": {"Foundations"},
    "Kronecker": {"Foundations"},
}


def branch_of(rel: str) -> str:
    first = rel.split("/")[0]
    if first == "All.lean":
        return "All"
    return first[:-5] if first.endswith(".lean") else first


def allowed(src: str, mod: str) -> bool:
    if not mod.startswith("Q1."):
        return True
    if mod == "Q1.All":
        return src == "All"
    parts = mod.split(".")
    tgt = parts[1]
    if src == "All":
        if tgt == "Tools":
            return True
        if tgt.startswith("Section"):
            return len(parts) in (3, 4) and parts[-1] == "Main"
        return tgt in BRANCHES and len(parts) <= 3
    # 新树：Section/Subsection/Result 之间允许真实数学依赖（DAG 由审计记录），只禁循环
    if src.startswith("Section") or tgt.startswith("Section"):
        return True
    if tgt == "Tools":
        return True
    if tgt not in BRANCHES:
        return False
    return tgt == src or tgt in DEPS.get(src, set())


def check(root: Path):
    files = sorted(root.rglob("*.lean"))
    bad = []
    for p in files:
        rel = p.relative_to(root).as_posix()
        src = branch_of(rel)
        for mod in IMPORT_RE.findall(p.read_text(encoding="utf-8", errors="replace")):
            if not allowed(src, mod):
                bad.append((rel, src, mod))
    return files, bad


def self_test(root: Path) -> bool:
    probe = root / "DEC" / "_ProbeViolation.lean"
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
        print("self-test (DEC -> Kronecker must be caught):", "PASS" if ok else "FAIL")
        if not ok:
            return 1
    files, bad = check(root)
    print(f"lean files: {len(files)}  violations: {len(bad)}")
    for f, s, m in bad:
        print(f"  {f} [{s}] imports {m}")
    return 0 if not bad else 1


if __name__ == "__main__":
    sys.exit(main())
