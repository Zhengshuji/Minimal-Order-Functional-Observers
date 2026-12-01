# Lean 声明映射表

> 00.01.01 已在本仓库形式化（见表一）；00.01.02 的 C1–C7 仍是 PR-1 的旧登记（见表二）。
> 表中必须写模块、声明、构建状态与公理审计；"某文件里有定理"不算映射。

## 一、映射粒度

- 一条**命题**（成果文档内的 C1、C2…）可以对应**多条** Lean 声明；
- 一条声明也可以被多条命题使用；
- 表中必须写：命题 ID、声明、文件、构建状态、公理审计、备注；
- 只写"某文件里有定理"不算映射。

## 二、00.01.01（本仓库，已完成）

| 数学内容 | 模块 | 声明 | 假设 | 状态 |
|---|---|---|---|---|
| 秩恒等式（矩阵，任意 `Fintype`） | `Q1.Compression.R00_01_01_RankIdentity.Main` | `rank_fromRows_eq_rank_add_rank_mul` | `N.mulVecLin.range = P.mulVecLin.ker` | 完整；LocalPass；Standard |
| 中间步骤 $\operatorname{rank}[P;M]=\operatorname{rank}P+\dim(M(\ker P))$ | 同上 | `rank_fromRows_add_map` | 无 | 完整 |
| 抽象线性映射形式 | 同上 | `finrank_range_prod` | `FiniteDimensional K E` | 完整 |
| "逐点张成"到 "range = ker" 的桥 | 同上 | `range_mulVecLin_eq_ker_of_forall` | 逐点等价 | 完整 |

旧工程（`q1-functional-observer`）的 `Q1Paper.rank_vstack_add_rank_mul` 是 `Fin` 索引的同一命题；
本仓库用任意 `Fintype` 重新形式化，旧声明不再作为主登记。

## 三、00.01.02（来自 PR-1）

| 命题 | 声明 | 旧文件 | 目标模块（P2 起） | 状态 |
|---|---|---|---|---|
| C1 | `rank_fromRows_eq_rank_add_rank_mul` | 已迁入 `R00_01_01_RankIdentity/Main.lean` | 由 00.01.01 提供 | 已完成（import 使用） |
| C1 | `finrank_range_prod` | 已迁入 `R00_01_01_RankIdentity/Auxiliary.lean` | 由 00.01.01 提供 | 已完成（import 使用） |
| C2 | `rawAlgebraic_iff_compressed` | `PaperI/Reduction/Compression/CompressionMatrix.lean` | `Q1/Compression/R00_01_02_CompressionCriterion/` | 待迁移 |
| C3 | `rawSpectral_iff_compressed` | 同上 | 同上 | 待迁移 |
| C4 | `DEC_complex_iff_compressed` + `exists_kernel_basis_matrix` + `range_mulVecLin_eq_ker_map_complex` | 三个文件 | `R00_01_02_CompressionCriterion/RealComplexBridge.lean`（**需新增打包定理**） | 待迁移 + 补齐 |
| C5 | `exists_factor_of_rawAlgebraic` | `CompressionMatrix.lean` | `R00_01_02_CompressionCriterion` | 待迁移 |
| C6 | `rank_HA_eq_rank_H_of_rawSpectral` | 同上 | 同上 | 待迁移 |
| C7 | `pencilMinors_gcd_isConst_iff_no_common_complex_root` | `PaperI/Algorithms/ZeroFreeRows/Claim16Gcd.lean` | 待定（先登记为 C7 的有理系数版） | 部分 |

"目标模块"一列是 P2 的计划，不是现状；迁移完成后必须由 `ClaimsCheck.lean` 的 `#check` 行覆盖。

## 三、维护规则

1. 新增声明 → 先在本表登记，再写 `ClaimsCheck.lean` 的 `#check`；
2. 声明改名 → 同一次提交里改表、改 `ClaimsCheck`、改 `Audit`；
3. 声明删除 → 先查引用（`LEAN_DECLARATION_INDEX.csv`），再改三处；
4. 表与 `ClaimsCheck.lean` 不一致时，CI 应失败（P2 实现 `check_claims.py`）。
