"""Check the domain-based Section 01 migration. Run --build from Linux/WSL."""
import argparse
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from foundations import ROOT, LEAN, AUDIT, closure

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--build", action="store_true")
args = parser.parse_args()
for script in ("scripts/blueprint.py", "scripts/lean/foundations.py"):
    subprocess.run([sys.executable, ROOT / script, "--check"], check=True)

targets = ["Q1.Foundations.Statements", "Q1.Foundations.Main", "Q1.Audit.Foundations"]
sources = closure(targets[-1])
names = set(re.findall(r"^#print axioms (\S+)", AUDIT.read_text(encoding="utf8"), re.M))
print(f"Isolated source set: {len(sources)} files, {len(names)} audit targets.")
if not args.build:
    sys.exit(0)

with tempfile.TemporaryDirectory(prefix="observer-foundations-") as tmp:
    out = Path(tmp)
    for file in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
        shutil.copy2(LEAN / file, out / file)
    packages = LEAN / ".lake/packages"
    if packages.exists():
        (out / ".lake").mkdir()
        (out / ".lake/packages").symlink_to(packages.resolve(), target_is_directory=True)
    else:
        subprocess.run(["lake", "exe", "cache", "get"], cwd=out, check=True)
    for path, _ in sources.values():
        dest = out / path.relative_to(LEAN)
        dest.parent.mkdir(exist_ok=True, parents=True)
        shutil.copy2(path, dest)
    for target in targets:
        subprocess.run(["lake", "build", target], cwd=out, check=True)
    run = subprocess.run(["lake", "env", "lean", AUDIT.relative_to(LEAN)],
                         cwd=out, text=True, encoding="utf8", stdout=subprocess.PIPE, check=True)
    print(run.stdout)
    reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", run.stdout)
    verified = set(re.findall(r"'([^']+)' does not depend on any axioms", run.stdout))
    for name, raw in reports:
        extra = set(re.split(r",\s*", raw.strip())) - {"propext", "Classical.choice", "Quot.sound"}
        if extra:
            sys.exit(f"{name}: unexpected axioms {extra}")
        verified.add(name)
    if not names or names != verified:
        sys.exit(f"audit discrepancy: {names ^ verified}")
    print(f"Verified {len(names)} goals in a fresh project.")
