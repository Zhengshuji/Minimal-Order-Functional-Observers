# 00.02 子空间与可实现性

子空间与可实现性（Section00）。

## Result

| 编号 | 名称 | Lean 状态 | 链接 |
|---|---|---|---|
| 00.02.01 | 可达行对与坐标计数 | 已形式化 | [00.02.01](00.02.01_可达行对与坐标计数.md) |
| 00.02.02 | 子空间夹逼与可实现性 | 已形式化 | [00.02.02](00.02.02_子空间夹逼与可实现性.md) |

## Lean 接口

- 00.02.01：`freePairSpace`、`mem_freePairSpace_iff`、`kappaObs`、`kappaObs_eq_mul_freePairSpace`、`finrank_le_freePairSpace_of_surjective`、`attainable_pairs`、`finrank_freePairSpace_le_two_mul`、`freePairSpace_eq_map_rowPairSpace`、`rowMul_mul`、`rowMulEquiv`、`finrank_freePairSpace_basis_change`
- 00.02.02：`sandwich`、`sandwich_converse`、`sandwich_converse_zero`、`sandwich_criterion`、`rowSpace_mul_le`、`exists_rows_mul_eq`

## 内部关系

- 00.02.02 依赖 00.02.01

## Tools
Subsection 级 Tools 暂无。

## Lean 入口
`Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.Main`
