#!/usr/bin/env python3
"""Import-graph policy check for lean/Q1 (architecture spec §八).

Exit code 0 iff no violation. `--self-test` plants a B01 -> B02 import and
requires the checker to catch it.
"""

from __future__ import annotations

import argparse
import re
import sys
import tempfile
from pathlib import Path

IMPORT_RE = re.compile(r"^\s*import\s+([\w.]+)", re.M)

ALLOWED = {
    "Core": ["Q1.Core"],
    "Models": ["Q1.Core", "Q1.Models"],
    "B00": ["Q1.Core", "Q1.Models", "Q1.B00_Common"],
    "B01": ["Q1.Core", "Q1.Models", "Q1.B00_Common.API", "Q1.B01_PaperI"],
    "B02": ["Q1.Core", "Q1.Models", "Q1.B00_Common.API", "Q1.B01_PaperI.API", "Q1.B02_PaperII"],
    "B03": ["Q1.Core", "Q1.Models", "Q1.B00_Common.API", "Q1.B03_PaperV"],
    "B04": ["Q1.Core", "Q1.Models", "Q1.B00_Common.API", "Q1.B04_Kronecker"],
    "Research": ["Q1.Core", "Q1.Models", "Q1.B00_Common", "Q1.B01_PaperI",
                 "Q1.B02_PaperII", "Q1.B03_PaperV", "Q1.B04_Kronecker", "Q1.Research"],
    "Examples": ["Q1.Core", "Q1.Models", "Q1.B00_Common", "Q1.B01_PaperI",
                 "Q1.B02_PaperII", "Q1.B03_PaperV", "Q1.B04_Kronecker"],
    "All": ["Q1.Core", "Q1.Models", "Q1.B00_Common", "Q1.B01_PaperI",
            "Q1.B02_PaperII", "Q1.B03_PaperV", "Q1.B04_Kronecker", "Q1.Research", "Q1.Examples"],
}

TOP = {
    "Core": "Core", "Models": "Models",
    "B00_Common": "B00", "B01_PaperI": "B01", "B02_PaperII": "B02",
    "B03_PaperV": "B03", "B04_Kronecker": "B04",
    "Research": "Research", "Examples": "Examples", "All": "All",
}


def zone_of(rel: str) -> str:
    rel = rel[3:] if rel.startswith("Q1/") else rel
    name = rel.split("/")[0]
    if name.endswith(".lean"):
        name = name[:-5]
    return TOP.get(name, "Other")


def allowed(zone: str, mod: str) -> bool:
    if zone not in ALLOWED:
        return False
    return any(mod == p or mod.startswith(p + ".") for p in ALLOWED[zone])


def check(root: Path):
    files = sorted(root.rglob("*.lean"))
    violations = []
    for p in files:
        rel = p.relative_to(root.parent).as_posix()
        zone = zone_of(rel)
        text = p.read_text(encoding="utf-8", errors="replace")
        for mod in IMPORT_RE.findall(text):
            if not mod.startswith("Q1"):
                continue
            if not allowed(zone, mod):
                violations.append((rel, zone, mod))
    return files, violations


def self_test(root: Path) -> bool:
    probe = root / "B01_PaperI" / "_ProbeViolation.lean"
    probe.parent.mkdir(parents=True, exist_ok=True)
    probe.write_text("import Q1.B02_PaperII\n", encoding="utf-8", newline="\n")
    try:
        _, v = check(root)
        return any("_ProbeViolation" in f for f, _, _ in v)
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
        print("self-test (B01 -> B02 must be caught):", "PASS" if ok else "FAIL")
        if not ok:
            return 1
    files, violations = check(root)
    print(f"lean files: {len(files)}  violations: {len(violations)}")
    for f, z, m in violations:
        print(f"  {f} [{z}] imports {m}")
    return 0 if not violations else 1


if __name__ == "__main__":
    sys.exit(main())
