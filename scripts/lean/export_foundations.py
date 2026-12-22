"""Export a chapter-free Lake project to a new directory."""
import argparse
import shutil
from pathlib import Path

from foundations import LEAN, closure

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("destination", type=Path)
args = parser.parse_args()
out = args.destination.resolve()
modules = closure("Q1.Audit.Foundations")
out.mkdir(parents=True, exist_ok=False)
for name in ("lean-toolchain", "lake-manifest.json"):
    shutil.copy2(LEAN / name, out / name)
config = (LEAN / "lakefile.toml").read_text(encoding="utf8")
config = config.split('[[lean_lib]]')[0].replace('"Q1.All"', '"Q1.Audit.Foundations"')
(out / "lakefile.toml").write_text(config + '[[lean_lib]]\nname = "Q1"\n', encoding="utf8")
for path, _ in modules.values():
    dest = out / path.relative_to(LEAN)
    dest.parent.mkdir(exist_ok=True, parents=True)
    shutil.copy2(path, dest)
shutil.copy2(LEAN / "Q1/Foundations/README.md", out / "Q1/Foundations/README.md")
(out / "README.md").write_text("""# 功能观测器基础理论

[模块导读](Q1/Foundations/README.md)

在已安装 elan 的环境中运行以下命令。首次获取 Mathlib 需要网络或本地缓存。

~~~sh
lake exe cache get
lake build Q1.Foundations.Statements
lake build Q1.Foundations.Main
lake build
lake env lean Q1/Audit/Foundations.lean
~~~

Statements 汇总独立规格。Main 汇总证明。默认目标逐条核对类型、打印公理依赖。
""", encoding="utf8")
print(f"Exported {len(modules)} Lean files to {out}")
