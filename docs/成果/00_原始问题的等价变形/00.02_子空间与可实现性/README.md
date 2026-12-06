# 00.02 子空间与可实现性

- 00.02.01 可达行对与坐标计数：`00.02.01_可达行对与坐标计数.md` —— Proposition 3（行对与坐标）、Claim 1（可达性）。
- 00.02.02 子空间夹逼与可实现性：`00.02.02_子空间夹逼与可实现性.md` —— Proposition 4（可实现性判据）、Claim 1（夹逼）。

## 接口

| Result | 核心接口 | Lean 入口 |
|---|---|---|
| 00.02.01 | `R00_02_01_AttainablePairs`、`freePairSpace`、`mem_freePairSpace_iff`、`kappaObs`、`pairCoordinates`、`unique_pair_coordinates`、`attainable_pairs` | `R00_02_01_AttainablePairs.Main` |
| 00.02.02 | `R00_02_02_Sandwich`、`sandwich`、`sandwich_converse`、`sandwich_converse_zero`、`sandwich_criterion` | `R00_02_02_Sandwich.Main` |

- Subsection Tools：暂无
- Lean 入口：`lean/Q1/Section00_EquivalentReformulation/Subsection02_Subspaces/Main.lean`
