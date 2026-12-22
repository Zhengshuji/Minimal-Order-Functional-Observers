"""Check Section 02 source layout. Use --build for actual compilation."""
from pathlib import Path
import argparse
import re
import shutil
import subprocess
import sys

root = Path(__file__).resolve().parents[2]
lean = root / "lean"
section = lean / "Q1/Section02_EquivalentReformulation"
target = "Q1.Section02_EquivalentReformulation.Main"
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--build", action="store_true")
args = parser.parse_args()
errors = []


def module(p):
    return ".".join(p.relative_to(lean).with_suffix("").parts)


files = {module(p): p.read_text(encoding="utf-8-sig") for p in section.rglob("*.lean")}
imports = {k: re.findall(r"^import (\S+)", v, re.M) for k, v in files.items()}
seen = set()


def walk(k, stack=()):
    if k in stack:
        errors.append("cycle: " + k)
        return
    if k in seen:
        return
    seen.add(k)
    if k not in files:
        errors.append("missing module: " + k)
        return
    for dep in imports[k]:
        if dep.startswith("Q1.Section02_"):
            walk(dep, stack + (k,))


walk(target)
errors.extend("not reachable: " + k for k in sorted(files.keys() - seen))
results = sorted(section.glob("Subsection*/R02_*"))
docs = sorted((root / "docs/成果").glob("02_*/*/02.??.??_*.md"))
doc_ids = {p.name[:8] for p in docs}
result_ids = {p.name[1:9].replace("_", ".") for p in results}
if result_ids - doc_ids:
    errors.append("result without document: " + ", ".join(sorted(result_ids - doc_ids)))
# Documented results without a Lean directory are allowed in Section 02 for now
# (02.05.03 and 02.05.05).
total = 0
pure_definition = {"R02_05_04_SubspaceRecovery"}
for d in results:
    prefix = module(d) + "."
    goals, proofs, checks = [], [], []
    for k, s in files.items():
        if not k.startswith(prefix):
            continue
        part = k[len(prefix):]
        role = part.split(".")[0]
        if role not in {"Statements", "Definitions", "Internal", "Main", "Proofs"}:
            errors.append("unclassified module: " + k)
        for dep in imports[k]:
            if dep.startswith(prefix):
                layer = dep[len(prefix):].split(".")[0]
                if role == "Definitions" or (role == "Statements" and layer != "Definitions"):
                    errors.append("wrong layer: " + k + " -> " + dep)
            elif ".R02_" in dep and not dep.endswith(".Main"):
                errors.append("nonpublic import: " + dep)
        decl = re.findall(
            r"^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+|partial\s+)*"
            r"(?:theorem|lemma) (\w+)",
            s,
            re.M,
        )
        if role in {"Main", "Definitions", "Statements"} and decl:
            errors.append("misplaced proof: " + k)
        if role == "Statements":
            goals.extend(re.findall(r"^abbrev (\w+)_statement : Prop :=", s, re.M))
            statement_lines = s.splitlines()
            for i, line in enumerate(statement_lines):
                m = re.match(r"^abbrev (\w+)_statement : Prop :=", line)
                if m and (i == 0 or statement_lines[i - 1].strip() != "-/"):
                    errors.append("statement without doc comment: " + k + "." + m.group(1))
        if role == "Proofs":
            proofs.extend(decl)
            checks.extend(re.findall(r"^example : (\w+)_statement := @\1$", s, re.M))
    if sorted(goals) != sorted(proofs) or sorted(goals) != sorted(checks):
        errors.append("statement/proof mismatch: " + d.name)
    if not goals and d.name not in pure_definition:
        errors.append("no statements: " + d.name)
    total += len(goals)
for p in (lean / "Q1").rglob("*.lean"):
    if section in p.parents or "archieve" in p.parts:
        continue
    for dep in re.findall(r"^import (Q1\.Section02_EquivalentReformulation\.\S+)", p.read_text(encoding="utf-8-sig"), re.M):
        if dep not in files:
            errors.append(f"{p}: stale import {dep}")
if errors:
    raise SystemExit("\n".join(errors))
print(f"Static layout OK: {len(results)} results, {len(files)} modules, {total} theorem pairs.", flush=True)
if args.build:
    verify = root / "scripts/lean/verify.py"
    if verify.exists():
        cmd = [sys.executable, str(verify), "--target", target]
        cwd = root
    elif shutil.which("lake"):
        cmd = ["lake", "build", target]
        cwd = lean
    else:
        raise SystemExit("Compilation unavailable: no scripts/lean/verify.py or lake")
    print(cmd, flush=True)
    raise SystemExit(subprocess.run(cmd, cwd=cwd).returncode)
