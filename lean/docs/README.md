# Lean 工程说明

Lean 工程在 `lean/`，按 Section / Subsection / Result 组织，与 `docs/成果/` 一一对应。

## 入口

- 当前入口：`Q1.All`（汇总 `Q1.Tools.LinearAlgebra`、Section01、Section02、Section04 的 `Main`）
- 旧 Section00、旧 Section02 证书、旧 Section04、Section05、Section06 的 Lean 已归档到 `lean/Q1/archieve/`，不参与当前 `Q1.All`
- 各 Section 入口：`lean/Q1/SectionXX_*/Main.lean`
- 各 Subsection 入口：`lean/Q1/SectionXX_*/SubsectionYY_*/Main.lean`
- Result 入口：`RXX_YY_ZZ_*/Main.lean`

## 构建与检查

```bash
cd lean && export PATH=$HOME/.elan/bin:$PATH && lake build Q1.All

python scripts/check_docs.py
python scripts/lean/check_dependency_closure.py
python scripts/lean/check_mapping.py
python scripts/lean/check_no_placeholders.py
python scripts/check_structure.py
python scripts/lean/check_import_graph.py
```

## 一键验证（Windows 侧）

`scripts/lean/verify.py` 把「同步 → 构建 → 静态检查」固化成一条命令，不产生任何 git 提交：

```bash
python scripts/lean/verify.py                 # 同步 + lake build Q1.All + 四个静态检查
python scripts/lean/verify.py --target Q1.Section02_EquivalentReformulation.Main
python scripts/lean/verify.py --only lean/Q1/.../Beta.lean --no-static
```

流程：用 rsync 把 Windows 工作区（含未提交改动）镜像到 WSL 的 `$HOME/q1-build/lean`，
`.lake` 仍指向共享缓存 `$HOME/q1-lake`；日志写 `.verify/build.log`，摘要写 `.verify/last.json`。
退出码：0 通过 / 2 环境 / 3 同步 / 4 构建 / 5 静态检查。
它只做本地验证，提交与推送到 GitHub 仍是独立步骤。

## 规范与历史

- 组织规范：[组织规范.md](组织规范.md)
- 依赖与覆盖审计（自动生成）：[DEPENDENCY_AUDIT.md](DEPENDENCY_AUDIT.md)
- 声明迁移记录（含未处理的错位）：[迁移记录.md](迁移记录.md)

