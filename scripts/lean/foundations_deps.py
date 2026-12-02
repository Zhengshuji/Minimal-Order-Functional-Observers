#!/usr/bin/env python3
"""Foundations dependency evidence collector.

Prints, for the seven Foundations results:
  1. project imports per result folder;
  2. cross-result declaration usage (token scan, excludes `import`/`open` lines);
  3. duplicate `def`/`abbrev` names across result folders.

Run from the repo root: python3 scripts/lean/foundations_deps.py
"""

from __future__ import annotations

import collections
import os
import re

BASE = "lean/Q1/Foundations"
FOLDERS = {
    "00.01.01": "R00_01_01_RankIdentity",
    "00.01.02": "R00_01_02_CompressionCriterion",
    "00.01.03": "R00_01_03_Monotonicity",
    "00.02.01": "R00_02_01_AttainablePairs",
    "00.02.02": "R00_02_02_Sandwich",
    "00.02.03": "R00_02_03_RowSpaceForm",
    "00.02.04": "R00_02_04_StructureBound",
}

TOKENS = {
    # 00.01.01
    "rank_fromRows_eq_rank_add_rank_mul": "00.01.01",
    "rank_fromRows_add_map": "00.01.01",
    "finrank_range_prod": "00.01.01",
    "range_mulVecLin_eq_ker_of_forall": "00.01.01",
    "pairMap": "00.01.01",
    # 00.01.02（定义）
    "rawAlgebraic": "00.01.02",
    "rawSpectral": "00.01.02",
    "compressedAlgebraic": "00.01.02",
    "compressedSpectral": "00.01.02",
    "SpectralCondition": "00.01.02",
    # 00.01.02（行空间 API）
    "rowSpace": "00.01.02",
    "rank_fromRows_eq_rank_iff": "00.01.02",
    "rank_fromRows_comm": "00.01.02",
    "rowSpace_fromRows": "00.01.02",
    "rank_eq_finrank_rowSpace": "00.01.02",
    "finrank_sup_eq_iff_le": "00.01.02",
    # 00.01.03
    "DEC": "00.01.03",
    "DEC_succ": "00.01.03",
    # 00.02.01
    "freePairSpace": "00.02.01",
    "kappaObs": "00.02.01",
    "attainable_pairs": "00.02.01",
    # 00.02.02
    "rowSpace_mul_le": "00.02.02",
    "sandwich": "00.02.02",
    "sandwich_converse": "00.02.02",
    # 00.02.03
    "pairRowSpace": "00.02.03",
    "pi1": "00.02.03",
    "pi2": "00.02.03",
    "piLam": "00.02.03",
    "conditions_via_W": "00.02.03",
    # 00.02.04
    "structure_bound": "00.02.04",
    "projections_eq_and_contained_S": "00.02.04",
}


def main() -> int:
    print("# Foundations dependency evidence\n")
    print("## imports\n")
    for rid, folder in FOLDERS.items():
        d = os.path.join(BASE, folder)
        mods = set()
        for f in sorted(x for x in os.listdir(d) if x.endswith(".lean")):
            for line in open(os.path.join(d, f), encoding="utf-8"):
                m = re.match(r"import\s+Q1\.Foundations\.(R\d{2}_\d{2}_\d{2}_[A-Za-z0-9_]+)", line)
                if m and not m.group(1).startswith(folder):
                    mods.add(m.group(1))
        print(f"- {rid}: {', '.join(sorted(mods)) or 'Mathlib only'}")

    print("\n## cross-result token usage\n")
    for rid, folder in FOLDERS.items():
        d = os.path.join(BASE, folder)
        own = {}
        for f in sorted(x for x in os.listdir(d) if x.endswith(".lean")):
            own[f] = open(os.path.join(d, f), encoding="utf-8").read()
        own_defs = set()
        for t in own.values():
            for tok in TOKENS:
                if re.search(rf"^\s*(?:noncomputable\s+)?(?:theorem|def|abbrev|lemma)\s+{re.escape(tok)}\b", t, re.M):
                    own_defs.add(tok)
        hits = collections.defaultdict(set)
        for f, t in own.items():
            body = "\n".join(
                l for l in t.split("\n") if not l.startswith("import ") and not l.strip().startswith("open ")
            )
            for tok, owner in TOKENS.items():
                if owner == rid or tok in own_defs:
                    continue
                if re.search(rf"(?<![A-Za-z0-9_.]){re.escape(tok)}(?![A-Za-z0-9_])", body):
                    hits[owner].add(tok)
        pretty = {k: sorted(v) for k, v in sorted(hits.items())}
        print(f"- {rid}: {pretty or 'none'}")

    print("\n## duplicate def/abbrev names\n")
    names = collections.defaultdict(list)
    pat = re.compile(r"^\s*(?:noncomputable\s+)?(?:def|abbrev)\s+([A-Za-z0-9_']+)")
    for folder in sorted(os.listdir(BASE)):
        d = os.path.join(BASE, folder)
        if not os.path.isdir(d):
            continue
        for f in os.listdir(d):
            if not f.endswith(".lean"):
                continue
            for i, line in enumerate(open(os.path.join(d, f), encoding="utf-8"), 1):
                m = pat.match(line)
                if m:
                    names[m.group(1)].append(f"{folder}/{f}:{i}")
    dups = {k: v for k, v in names.items() if len(v) > 1}
    print(dups if dups else "none")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
