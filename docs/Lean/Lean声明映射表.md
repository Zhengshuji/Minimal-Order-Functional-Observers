# Lean 声明映射表

> 状态：P1 空工程。本表在 P2 起由 `ClaimsCheck.lean` + `audit/` 的声明索引共同维护；
> 现在只登记**审计已经确认的映射**（来源：`audit/00.01.01_LEAN_MAPPING.md`）。

## 一、映射粒度

- 一条**命题**（成果文档内的 C1、C2…）可以对应**多条** Lean 声明；
- 一条声明也可以被多条命题使用；
- 表中必须写：命题 ID、声明、文件、构建状态、公理审计、备注；
- 只写"某文件里有定理"不算映射。

## 二、当前已审计的映射（00.01.01，来自 PR-1）

| 命题 | 声明 | 旧文件 | 目标模块（P2 起） | 状态 |
|---|---|---|---|---|
| C1 | `rank_vstack_add_rank_mul` | `Core/LinearAlgebra/RankIdentityMatrix.lean` | `Q1.Core.Matrices.Rank` | 待迁移 |
| C1 | `finrank_range_prod` | `Core/LinearAlgebra/RankIdentity.lean` | `Q1.Core.LinearAlgebra.RankIdentity` | 待迁移 |
| C2 | `rawAlgebraic_iff_compressed` | `PaperI/Reduction/Compression/CompressionMatrix.lean` | `Q1.B00_Common.L01.D01_Compression` | 待迁移 |
| C3 | `rawSpectral_iff_compressed` | 同上 | 同上 | 待迁移 |
| C4 | `DEC_complex_iff_compressed` + `exists_kernel_basis_matrix` + `range_mulVecLin_eq_ker_map_complex` | 三个文件 | `D01_Compression/RealComplexBridge.lean`（**需新增打包定理**） | 待迁移 + 补齐 |
| C5 | `exists_factor_of_rawAlgebraic` | `CompressionMatrix.lean` | `D01_Compression` | 待迁移 |
| C6 | `rank_HA_eq_rank_H_of_rawSpectral` | 同上 | 同上 | 待迁移 |
| C7 | `pencilMinors_gcd_isConst_iff_no_common_complex_root` | `PaperI/Algorithms/ZeroFreeRows/Claim16Gcd.lean` | 待定（先登记为 C7 的有理系数版） | 部分 |

"目标模块"一列是 P2 的计划，不是现状；迁移完成后必须由 `ClaimsCheck.lean` 的 `#check` 行覆盖。

## 三、维护规则

1. 新增声明 → 先在本表登记，再写 `ClaimsCheck.lean` 的 `#check`；
2. 声明改名 → 同一次提交里改表、改 `ClaimsCheck`、改 `Audit`；
3. 声明删除 → 先查引用（`LEAN_DECLARATION_INDEX.csv`），再改三处；
4. 表与 `ClaimsCheck.lean` 不一致时，CI 应失败（P2 实现 `check_claims.py`）。
