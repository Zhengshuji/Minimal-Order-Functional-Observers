# Section 02 五层框架初步迁移记录（2026-12-22）

## 范围

本次把 `lean/Q1/Section02_EquivalentReformulation` 中已有 Lean 源码的 12 个 Result 初步拆分为五层框架：

- `Definitions.lean`：对象、变量、类型与定义；
- `Statements.lean`：正文条目的独立命题 `_statement`；
- `Proofs/`：正文证明与 `example : <name>_statement := @<name>` 类型核对；
- `Internal/`：辅助引理；依赖正文目标的后继辅助引理单列在 `Internal/Consequences.lean`；
- `Main.lean`：只做汇总与接口暴露。

目标集取自成果文档 §5 中实际存在且标记为已迁移/部分迁移的定理声明；文档中尚未实现的新接口不创建空壳声明。初版迁移保留原 `Main.lean` 中已有的声明名、类型和证明体；新增的仅是 `_statement` 类型、`example` 核对及必要的模块文档。后续 02.04.02 P0 补写新增了显式秩接口与实空间谱上下界接口，并将该条的 `graphSubspace` 由复版本改为实图空间（见下文“02.04.02 P0 补写”）。`Main.lean` 继续导入各层模块，以保持既有下游 import 兼容（后续如需收紧公开接口，再从 `Main` 移除 `Internal` 导入）。

## 逐 Result 状态

| Result | 目标定理数 | 本次建立的模块 | 备注 |
|---|---:|---|---|
| 02.01.01 | 6 | Definitions, Statements, Proofs.Compression, Internal.Auxiliary | |
| 02.01.02 | 4 | Definitions, Statements, Proofs.Projections, Proofs.ProjectionsDerived, Internal.Auxiliary, Internal.Consequences | 一个正文目标依赖内部后继引理，故拆出 Derived 证明文件 |
| 02.02.01 | 5 | Definitions, Statements, Proofs.Compression, Internal.Auxiliary, Internal.Consequences | 有辅助引理依赖正文目标 |
| 02.02.02 | 5 | Definitions, Statements, Proofs.Coordinates, Internal.Auxiliary, Internal.Consequences | 有辅助引理依赖正文目标 |
| 02.03.01 | 3 | Definitions, Statements, Proofs.Quotient, Internal.Auxiliary | |
| 02.03.02 | 3 | Statements, Proofs.Bounds, Main | 本条无自有定义，未建立空的 Definitions；无辅助引理，未建立 Internal |
| 02.03.03 | 3 | Definitions, Statements, Proofs.MaxFeasible, Internal.Auxiliary | |
| 02.04.01 | 4 | Definitions, Statements, Proofs.Threshold, Internal.Auxiliary | |
| 02.04.02 | 8 | Definitions, Statements, Proofs.Tightness, Internal.Auxiliary | 保留原 `section` 变量与局部实例上下文；P0 补写 5 个目标，`graphSubspace` 改为实图空间 |
| 02.05.01 | 8 | Definitions, Statements, Proofs.Bounds, Internal.Auxiliary | |
| 02.05.02 | 1 | Definitions, Statements, Proofs.FeasibleSpace | 无辅助引理，未建立 Internal |
| 02.05.04 | 0 | Definitions, Main | 纯定义 Result，按需只保留两层 |

合计 12 个 Result、77 个模块、50 对独立命题与证明。

## 已知文档接口缺口（未在本次补写）

以下名称出现在成果文档 §5 的“建议 Lean 接口”列中，但当前 Lean 中没有同名声明；本次没有为它们创建空壳或弱化声明。它们仍是后续语义/形式化验收的待办：

- **02.01.02**：`PairProjections`、`pairSpaceAndW`；当前由分离的 `pi1`、`pi2`、`piLam`、`piInf`、`pairMatrixSpace`、`compressedPairSpace` 等定义承担。
- **02.05.01**：`RationalLinearAlgebraTools`、`bareiss_exact_elimination`、`rational_linear_algebra_bounds`、`rational_linear_algebra_poly_summary`。
- **02.05.02**：`observablePower_bits`、`system_data_itemwise_bounds`、`system_preprocessing_costBound`。
- **02.05.04**：`subspace_inclusion_quotient`、`subspacePath_recovery_cost`。
- **02.05.03、02.05.05**：有成果文档但没有 Lean Source 目录，本次未创建空入口。

另外，`02.05.01`、`02.05.02`、`02.05.04` 的 `results.json` 状态仍是 `partial`，本次未改这些状态登记；`02.01.01` 等仍为 `complete` 的结果也没有因为本次结构迁移重新做数学语义验收。`02.04.02` 在 P0 补写后按当前覆盖登记为 `complete`；这不替代对 `02.01–02.04` 其余条目的逐条数学语义复核。

## 02.04.02 P0 补写

按用户复核意见，在 02.04.02 中补写了以下目标：

- `spectral_extension_bounds`：把实空间上的谱上下界 `a ≤ ω ≤ s₀+t-1` 作为本条的独立声明导出（底层复用已建立的 `Tools.SpectralLowerBound.spectral_extension_bounds`）；
- `graphSubspace_eq_graphMap_range`：实图空间等于实线性映射 `graphMap` 的像；
- `graph_spectral_iff_rank`：图空间的复谱条件等价于无坐标显式秩条件 `graphRank G b z = dim E`；
- `tight_iff_exists_graph_rank`：在 `E = π₁W₀ ⊔ π₂W₀` 的核心情形下（statement 中为 `hU`），紧性判据由一般 `FeasiblePairSpace` 形式补成显式秩形式；一般环境空间上的 `tight_graph_iff` 仍保留；
- `qMin_spectral_lower_bound`：将谱下界接到原问题的 `qMin`，得到 `qMin ≥ r₀ + max(0, a - s₀ + 1)`。

同时把 `graphSubspace` 从复版本改为实图空间，并把文档 §3.6 改为 `α ∈ ℝ`、§3.7 明确复化后的显式秩条件。`results.json` 与成果索引按当前覆盖把 02.04.02 同步为 `complete` / 完整形式化。

## 文档与检查入口同步

- 12 篇已有 Lean 目录的 Result 文档在 §5 增加了五层框架入口、模块链接与指向本迁移记录的链接。初版迁移未改动原 §5 表格的条目名称和状态；后续 02.04.02 P0 补写同步更新了该条 §5 的接口列，并将对应条目改为已迁移。
- [Section 02 README](../../docs/成果/02_等价变形及系统结构研究/README.md) 增加了迁移说明；`lean/docs/README.md`、`Lean计划.md`、`组织规范.md` 和 `CLAUDE.md` 的检查命令/框架说明加入了 Section 02 的当前状态与 `check_section02_layout.py`。

## 本次为确保可拆分而做的技术调整

- 为使拆分后的 `Proofs` 能引用原 `Main` 中声明为 `private` 的辅助定理，移除了 `02.01.01` 与 `02.03.01` 若干辅助声明的 `private` 修饰；声明名和类型不变。
- `02.05.01` 中原先非限定的 `nat_size_mul_le` 因 Section 01 同时暴露同名引理而出现歧义，改为显式限定到 `Q1.Section02_EquivalentReformulation.Tools.RationalBitLen.nat_size_mul_le`；证明内容未变。
- `02.04.02` 的局部乘积模实例改为匿名 `local instance` 以避免跨模块同名声明冲突；`Statements` 中对应命题用 `letI` 复现原来的实例解析条件。该 Result 的命题类型与定理类型已通过 `example` 核对。
- 所有 `_statement` 都附有原文条目与当前覆盖范围说明；这些说明是“结构迁移级”说明，不是逐条完成的语义复核记录。
- 02.04.02 的实图空间改用实版本 `graphSubspace`，并新增 `graphRank`；新建的复化桥接引理仅作为该 Result 的内部支持，未改弱原 `tight_graph_iff` 的一般环境空间版本。

## 验证结果

- `python scripts/lean/check_section02_layout.py`：
  `Static layout OK: 12 results, 77 modules, 50 theorem pairs.`
- `lake build Q1.Section02_EquivalentReformulation.Main`（WSL）：
  `Build completed successfully (9171 jobs).`
- 仅导入 `Q1.Section02_EquivalentReformulation.Main` 的核查模块对 50 个目标定理执行 `#print axioms`：全部成功，公理依赖仅为 `propext`、`Classical.choice`、`Quot.sound`。
- `python scripts/lean/check_dependency_closure.py`、`check_mapping.py`、`check_no_placeholders.py`、`check_import_graph.py`：通过。
- 原有声明名对比：12 个 Result 的原 `Main.lean` 声明名全部能在新文件中找到；初版迁移新增 45 个 `_statement`，02.04.02 补写使目标对增至 50。
- `check_docs.py` 的旧格式异常与 `check_structure.py` 的 README 缺条是项目既有问题，本次未修改。
