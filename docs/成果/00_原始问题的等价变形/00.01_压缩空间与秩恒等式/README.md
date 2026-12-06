# 00.01 压缩空间与秩恒等式

- 00.01.01 秩恒等式：`00.01.01_秩恒等式.md` —— Claim 1（中间式）。
- 00.01.02 压缩判据（代数与谱形式）：`00.01.02_压缩判据（代数与谱形式）.md` —— Claim 1（行空间形式）。

## 接口

| Result | 核心接口 | Lean 入口 |
|---|---|---|
| 00.01.01 | `R00_01_01_RankIdentity`、`rank_fromRows_add_map`、`finrank_range_prod`、`range_mulVecLin_eq_ker_of_forall`、`rank_fromRows_eq_rank_add_rank_mul`、`ker_dualAnnihilator_eq_rowSpace` | `R00_01_01_RankIdentity.Main` |
| 00.01.02 | `R00_01_02_CompressionCriterion`、`claim1_rowSpace`、`claim1_rowSpace_compressed`、`claim2_factor`、`claim3_pointwise`、`claim3_pencil_eq` | `R00_01_02_CompressionCriterion.Main` |

- Subsection Tools：暂无
- Lean 入口：`lean/Q1/00_原始问题的等价变形/00.01_压缩空间与秩恒等式/Main.lean`
