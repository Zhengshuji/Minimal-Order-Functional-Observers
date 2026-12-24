"""Check a theory group's blueprint, statement closure and isolated build."""
import argparse
import architect
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from foundations import ROOT, LEAN, closure, foreign_nodes, group, save

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--build", action="store_true")
parser.add_argument("--group", default="foundations")
parser.add_argument("--write-graph", action="store_true", help="refresh the inferred graph after audit")
args = parser.parse_args()
if args.write_graph and not args.build:
    parser.error("--write-graph requires --build")

subprocess.run([sys.executable, ROOT / "scripts/lean/foundations.py",
                "--group", args.group, "--check"], check=True)

g = group(args.group)
audit_module = ".".join(g.audit.relative_to(LEAN).with_suffix("").parts)
targets = [g.spec, g.impl, audit_module]
sources = closure(audit_module)
if g.architect:
    architect.check_boundary(sources)
names = set(re.findall(r"^#print axioms (\S+)", g.audit.read_text(encoding="utf8"), re.M))
print(f"{g.name}: isolated source set {len(sources)} files, {len(names)} audit targets.")
if not args.build:
    sys.exit(0)

with tempfile.TemporaryDirectory(prefix=f"observer-{g.name}-") as tmp:
    out = Path(tmp)
    for file in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
        shutil.copy2(LEAN / file, out / file)
    packages = LEAN / ".lake/packages"
    if packages.exists():
        (out / ".lake").mkdir()
        (out / ".lake/packages").symlink_to(packages.resolve(), target_is_directory=True)
    else:
        subprocess.run(["lake", "exe", "cache", "get"], cwd=out, check=True)
    # Stage sources as well as builds, so a specification cannot see proof files.
    for target in targets:
        for path, _ in closure(target).values():
            dest = out / path.relative_to(LEAN)
            if not dest.exists():
                dest.parent.mkdir(exist_ok=True, parents=True)
                shutil.copy2(path, dest)
        subprocess.run(["lake", "build", target], cwd=out, check=True)
    run = subprocess.run(["lake", "env", "lean", g.audit.relative_to(LEAN)],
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
    if g.architect:
        foreign = foreign_nodes(g.name) if g.nodes else {}
        architect.export(g, sources, out, save, check=not args.write_graph, foreign=foreign)

# 验收通过后，在 WSL 中把当前项目同步到查看副本（非 WSL/CI 会跳过）。
import sync_view  # noqa: E402
try:
    sync_view.sync()
except subprocess.CalledProcessError as exc:
    sys.exit(f"Lean 验收通过，但同步 WSL 查看副本失败: {exc}")
