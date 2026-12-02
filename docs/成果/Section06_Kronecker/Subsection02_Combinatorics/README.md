# 06.02 组合判据与动态规划

- 06.02.01 固定分裂型的选列判据：`06.02.01_固定分裂型的选列判据.md` —— （见文档 2.4）
- 06.02.02 前缀判据：`06.02.02_前缀判据.md` —— 结论 68（前缀判据）。
- 06.02.03 动态规划与压缩：`06.02.03_动态规划与压缩.md` —— 结论 69（DP 与压缩）。

## 接口

| Result | 核心接口 | Lean 入口 |
|---|---|---|
| 06.02.01 | `tight_union`、`tight_inter`、`hall_sup_of_tight`、`PinnedRado` | `R06_02_01_ColumnSelection.Main` |
| 06.02.02 | `sup_eq_min`、`hall_iff_prefix`、`hall_iff_prefix_columns` | `R06_02_02_PrefixCriterion.Main` |
| 06.02.03 | 未形式化 | — |

- Subsection Tools：暂无
- Lean 入口：`lean/Q1/Section06_Kronecker/Subsection02_Combinatorics/Main.lean`
