#!/usr/bin/env python3
"""Dependency-closure audit for the Q1 Lean tree.

Reads `lean/docs/results.json` (the machine-readable result registry) and checks:

R1. every registry entry has a real folder with `Main.lean`, and every
    on-disk result folder (`lean/Q1/<branch>/R*`) is registered;
R2. a `complete` result may only require `complete` results (no skipped
    dependencies);
R3. a `partial` result must list at least one missing item (coverage stated);
R4. the `requires` relation is acyclic;
R5. no reverse imports: if A imports B and B (transitively) requires A, fail;
R6. every declared claim name actually occurs in the result folder's sources.

`--self-test` mutates the registry in memory (a complete result requiring a
partial one) and requires the checker to reject it.
`--render PATH` writes a Markdown table from the registry.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

FOLDER_RE = re.compile(r"^R\d{2}_\d{2}_\d{2}_")
IMPORT_RE = re.compile(r"^import\s+Q1\.([A-Za-z0-9_.]+)", re.M)


def load_registry(path: Path):
    data = json.loads(path.read_text(encoding="utf-8"))
    results = {r["id"]: r for r in data["results"]}
    return results


def folder_of(root: Path, res: dict) -> Path:
    return root / "lean/Q1" / res["branch"] / res["folder"]


def closure(results, start):
    seen = set()
    stack = list(results[start]["requires"])
    while stack:
        r = stack.pop()
        if r in seen or r not in results:
            continue
        seen.add(r)
        stack.extend(results[r]["requires"])
    return seen


def check(root: Path, results, quiet=False):
    errors = []

    # R1: folders <-> registry
    disk = set()
    for branch_dir in (root / "lean/Q1").glob("*"):
        if not branch_dir.is_dir():
            continue
        for d in branch_dir.rglob("R[0-9][0-9]_*"):
            if "preview" in d.relative_to(root / "lean/Q1").parts:
                continue
            if d.is_dir() and FOLDER_RE.match(d.name) and any(d.rglob("*.lean")):
                disk.add((d.parent.relative_to(root / "lean/Q1").as_posix(), d.name))
    reg = {(r["branch"], r["folder"]) for r in results.values()}
    for b, f in sorted(reg - disk):
        errors.append(f"R1: registry entry {b}/{f} has no folder")
    for b, f in sorted(disk - reg):
        errors.append(f"R1: folder {b}/{f} is not in results.json")
    for r in results.values():
        main = folder_of(root, r) / "Main.lean"
        if not main.exists():
            errors.append(f"R1: {r['id']} has no Main.lean")

    # R2/R3
    for r in results.values():
        if r["status"] == "complete":
            for dep in r["requires"]:
                if dep not in results:
                    errors.append(f"R2: {r['id']} (complete) requires {dep}, which is not migrated")
                elif results[dep]["status"] != "complete":
                    errors.append(f"R2: {r['id']} (complete) requires {dep} ({results[dep]['status']})")
        elif r["status"] == "partial":
            if not r.get("missing"):
                errors.append(f"R3: {r['id']} is partial but lists no missing item")
        else:
            errors.append(f"R3: {r['id']} has unknown status {r['status']!r}")

    # R4: cycles
    for rid in results:
        if rid in closure(results, rid):
            errors.append(f"R4: dependency cycle through {rid}")

    # R5: reverse imports
    for r in results.values():
        d = folder_of(root, r)
        if not d.exists():
            continue
        imported = set()
        for f in d.rglob("*.lean"):
            for mod in IMPORT_RE.findall(f.read_text(encoding="utf-8")):
                imported.add(mod)
        for other in results.values():
            if other["id"] == r["id"]:
                continue
            prefix = f"{other['branch']}.{other['folder']}"
            if other["branch"] != r["branch"]:
                continue
            if any(m == prefix or m.startswith(prefix + ".") for m in imported):
                if r["id"] in closure(results, other["id"]):
                    errors.append(
                        f"R5: {r['id']} imports {other['id']} but {other['id']} requires {r['id']} (reverse dependency)")

    # R6: claims exist
    for r in results.values():
        d = folder_of(root, r)
        if not d.exists():
            continue
        text = "\n".join(p.read_text(encoding="utf-8") for p in d.rglob("*.lean"))
        for c in r.get("claims", []):
            if c not in text:
                errors.append(f"R6: {r['id']} claims {c}, but it does not occur in {r['folder']}")

    if errors:
        print(f"dependency audit: {len(errors)} violation(s)")
        for e in errors:
            print("  " + e)
    elif not quiet:
        print(f"dependency audit: OK ({len(results)} results, "
              f"{sum(1 for r in results.values() if r['status'] == 'complete')} complete, "
              f"{sum(1 for r in results.values() if r['status'] == 'partial')} partial)")
    return errors


def self_test(root: Path, results):
    import copy
    # plant: a complete result that requires a partial one
    cand = None
    for rid, r in results.items():
        if r["status"] == "complete":
            for dep in r["requires"]:
                if dep in results:
                    cand = (rid, dep)
                    break
        if cand:
            break
    if not cand:
        print("self-test: no complete result with dependency")
        return 1
    rid, dep = cand
    mutated = copy.deepcopy(results)
    mutated[dep]["status"] = "partial"
    mutated[dep]["missing"] = ["self-test gap"]
    errs = check(root, mutated, quiet=True)
    ok = any("R2" in e and rid in e for e in errs)
    # plant: a partial result with no missing item
    partial_id = next(k for k, v in results.items() if v["status"] == "partial")
    mutated2 = copy.deepcopy(results)
    mutated2[partial_id]["missing"] = []
    errs2 = check(root, mutated2, quiet=True)
    ok = ok and any("R3" in e for e in errs2)
    print("self-test (complete→partial and partial-without-gap must be caught): " + ("PASS" if ok else "FAIL"))
    return 0 if ok else 1


def render(root: Path, results, out: Path):
    lines = ["# 成果依赖与覆盖审计（自动生成）", "",
             "> 由 `scripts/lean/check_dependency_closure.py --render` 生成；数据源 `lean/docs/results.json`。",
             "> `complete` 的成果不得依赖 `partial`/未迁成果；`partial` 必须写明缺口。", "",
             "| 成果 | 分支 | 状态 | 依赖 | 已形式化的主要声明 | 缺口 |",
             "|---|---|---|---|---|---|"]
    for r in sorted(results.values(), key=lambda x: x["id"]):
        req = "、".join(r["requires"]) if r["requires"] else "—"
        claims = "、".join(f"`{c}`" for c in r["claims"])
        miss = "；".join(r.get("missing", [])) if r.get("missing") else "—"
        lines.append(f"| {r['id']} | {r['branch']} | {r['status']} | {req} | {claims} | {miss} |")
    out.write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")
    print(f"rendered {out}")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--registry", default="lean/docs/results.json")
    ap.add_argument("--root", default=".")
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--render")
    args = ap.parse_args()
    root = Path(args.root).resolve()
    results = load_registry(root / args.registry)
    if args.self_test:
        return self_test(root, results)
    errors = check(root, results)
    if args.render:
        render(root, results, root / args.render)
    return 0 if not errors else 1


if __name__ == "__main__":
    sys.exit(main())
