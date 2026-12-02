# 00.01 压缩空间与秩恒等式

压缩空间与秩恒等式（Section00）。

## Result

| 编号 | 名称 | Lean 状态 | 链接 |
|---|---|---|---|
| 00.01.01 | 秩恒等式 | 已形式化 | [00.01.01](00.01.01_秩恒等式.md) |
| 00.01.02 | 压缩判据（代数与谱形式） | 已形式化 | [00.01.02](00.01.02_压缩判据（代数与谱形式）.md) |

## Lean 接口

- 00.01.01：`rank_fromRows_add_map`、`finrank_range_prod`、`range_mulVecLin_eq_ker_of_forall`、`rank_fromRows_eq_rank_add_rank_mul`
- 00.01.02：`claim1_rowSpace`、`claim1_rowSpace_compressed`、`claim2_factor`、`claim3_pointwise`、`claim3_pencil_eq`、`claim4_rank_eq`、`compression_criterion`

## 内部关系

- 00.01.02 依赖 00.01.01

## Tools
Subsection 级 Tools 暂无。

## Lean 入口
`Q1.Section00_EquivalentReformulation.Subsection01_Compression.Main`
