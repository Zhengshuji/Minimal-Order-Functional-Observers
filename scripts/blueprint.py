"""Generate the pilot reading guide from the blueprint and the proof import closure."""
import re
import sys
from pathlib import Path

root = Path(__file__).resolve().parents[1]
spec = root / "blueprint/Observer/ObservableExtension.md"
guide = root / "generated/observable-extension.md"
seen = set()
locations = {}


def scan(source):
    if source in seen:
        return
    seen.add(source)
    for line, raw in enumerate(source.read_text(encoding="utf8").splitlines(), 1):
        if m := re.match(r"^import (Q1\.[\w.]+)", raw):
            scan((root / "lean").joinpath(*m[1].split(".")).with_suffix(".lean"))
        if m := re.match(r"^(?:noncomputable )?(?:def|theorem|lemma|abbrev) (\w+)", raw):
            locations.setdefault(m[1], []).append((source, line))


scan(root / "lean/Q1/Observer/Existence/ObservableExtension.lean")
body = spec.read_text(encoding="utf8")
link = re.search(r"\[正文与量词\]\(([^#]+)#([^)]+)\)", body)
if not link or f'id="{link[2]}"' not in (spec.parent / link[1]).read_text(encoding="utf8"):
    sys.exit("正文锚点缺失")
rows = {}
for raw in body.split("|---|---|---|---|\n", 1)[1].splitlines():
    key, label, name, needs = map(str.strip, raw.strip("|").split("|"))
    if not key or key in rows or set(needs.split()) - rows.keys():
        sys.exit(f"重复 ID 或依赖未在前面声明 {key} {needs}")
    if len(locations.get(name, [])) != 1:
        sys.exit(f"声明缺失或短名不唯一 {name}")
    path, line = locations[name][0]
    rows[key] = (label, name, needs.split(), path.relative_to(root).as_posix(), line)

out = ["# 可行扩充的 Lean 阅读指南", "",
       "[数学规格](../blueprint/Observer/ObservableExtension.md) · [公理检查入口](../lean/Q1/Audit/ObservableExtension.lean)", "",
       "先读核心见证，再沿依赖回查。表格按构建思路排列。链接只证明找到了源码，验收见[试点记录](../management/README.md)。", "",
       "| 责任 | 源码 |", "|---|---|"]
edges = []
for key, (label, name, deps, path, line) in rows.items():
    out.append(f"| {label} | [{name}](../{path}#L{line}) |")
    for dep in deps:
        edges.append(f'    {dep.replace(".", "_")}["{rows[dep][0]}"] --> {key.replace(".", "_")}["{label}"]')
result = "\n".join(out + ["", "## 数学依赖", "", "~~~mermaid", "flowchart TD", *edges, "~~~", ""])
if "--check" in sys.argv:
    if not guide.exists() or guide.read_text(encoding="utf8") != result:
        sys.exit("请重新运行 python scripts/blueprint.py")
else:
    guide.parent.mkdir(exist_ok=True)
    guide.write_text(result, encoding="utf8")
print(len(rows), "nodes,", len(edges), "edges")
