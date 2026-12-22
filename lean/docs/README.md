# Lean 工程说明

> Section 01 已采用[独立领域模块与分阶段验收规范](../../management/Foundations.md)。下文的目录镜像、试点状态和手工记录仅供历史参考。

Lean 工程在 `lean/`，按 Section / Subsection / Result 组织，与 `docs/成果/` 一一对应。

## 如何开始

- 新增或核对成果先读 [组织规范](组织规范.md) §8–§9。正文有疑义看 §10，外部文献、其他研究和开放问题看 §11，验收与冻结看 §12–§13。
- 批量迁移先做 [实施计划](Lean计划.md) §0 的四篇试点。逐项检查器仍在规划中，当前盘点只提供静态证据。

## 入口

- 当前入口：`Q1.All`（汇总 `Q1.Tools.LinearAlgebra`、Section01、Section02、Section04、Section05 的 `Main`）
- 旧 Section00、旧 Section02 证书、旧 Section04、Section05、Section06 的 Lean 已归档到 `lean/Q1/archieve/`，不参与当前 `Q1.All`
- 各 Section 入口：`lean/Q1/SectionXX_*/Main.lean`
- 各 Subsection 入口：`lean/Q1/SectionXX_*/SubsectionYY_*/Main.lean`
- Result 入口：`RXX_YY_ZZ_*/Main.lean`

## 构建与检查

```bash
(cd lean && lake build Q1.All)

python scripts/check_docs.py
python scripts/lean/check_dependency_closure.py
python scripts/lean/check_mapping.py
python scripts/lean/check_no_placeholders.py
python scripts/check_structure.py
python scripts/lean/check_import_graph.py
python scripts/lean/check_section01_layout.py
python scripts/lean/check_section02_layout.py
```

## 当前进度

从 [执行计划](Lean计划.md) 和 [逐篇盘点](Lean盘点.md) 开始。仓库根目录运行 `python scripts/lean/inventory.py` 检查变化。Section03 另行在 lean 目录运行 `lake build Q1.Section03_ParametricComplexity.Main`。依赖报告包含历史记录，不能直接用作当前完成率。

Section 01 已按 §9.1 的分层框架重构（Main / Definitions / Statements / Proofs / Internal），见 [Section01 重构记录](Section01重构记录.md) 与 `python scripts/lean/check_section01_layout.py`；其他 Section 迁移时沿用同一框架。 逐条语义复核状态见 [Section01 语义复核](Section01语义复核.md)。

Section 02 的 12 个已有 Lean 目录已完成初步五层拆分（77 个模块、50 对独立命题/证明），见 [Section02 迁移记录](Section02迁移记录.md) 与 `python scripts/lean/check_section02_layout.py`。结构迁移已完成；02.04.02 的显式秩判据与实空间谱上下界、`qMin` 下界已补写，02.05.03、02.05.05 仍无 Lean 目录，其余文档接口与逐条语义复核待后续进行。

## 规范与历史

- 组织规范：[组织规范.md](组织规范.md)
- 试点复核记录：[试点复核记录.md](试点复核记录.md)
- 依赖与覆盖审计（自动生成）：[DEPENDENCY_AUDIT.md](DEPENDENCY_AUDIT.md)
- 声明迁移记录（含未处理的错位）：[迁移记录.md](迁移记录.md)

