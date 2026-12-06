# 06.02 组合判据与动态规划

## 本节成果

- **06.02.01 固定分裂型的选列判据。** 固定分裂型 $(e_j)$ 后，存在处处独立的列，当且仅当逐点 Hall 条件成立，且最大紧集 $B$ 的一般独立代表处处独立。紧集对并与交封闭，故最大紧集存在且唯一。
- **06.02.02 前缀判据。** 在嵌套允许空间下，紧集只能是前缀，判据化为对每个前缀
  $$
  c(e_j)\ge j,\qquad
  g(e_j)=j\ \Longrightarrow\ \sum_{i\le j}e_i=D_{\det}(e_j).
  $$
- **06.02.03 动态规划与压缩。** 状态只记列数、末项与累计次数；同状态可合并，“最大末项压缩”保留全部可达维数。另给出
  $$
  D_{\det}(e)=g\,e+\deg\delta+v_\infty.
  $$

## 接口

| Result | Lean 模块 | 主要声明 |
|---|---|---|
| 06.02.01 | `lean/Q1/Section06_Kronecker/Subsection02_Combinatorics/R06_02_01_ColumnSelection/Main.lean` | `tight_union`、`tight_inter`、`hall_sup_of_tight` |
| 06.02.02 | `lean/Q1/Section06_Kronecker/Subsection02_Combinatorics/R06_02_02_PrefixCriterion/Main.lean` | `sup_eq_min`、`hall_iff_prefix`、`hall_iff_prefix_columns` |
| 06.02.03 | `lean/Q1/Section06_Kronecker/Subsection02_Combinatorics/R06_02_03_Combinatorics/Main.lean` | DP 数值层与压缩相关声明 |

- 06.02.01/02 的组合与关联消元已形式化，覆盖前提仍待从右块标架证明。
- 06.02.03 的 DP 数值层已形式化；几何前缀轮廓、Smith/截断与 Claim 10 未形式化。

- Subsection Tools：暂无
- Lean 入口：`lean/Q1/Section06_Kronecker/Subsection02_Combinatorics/Main.lean`

## 依赖

- **06.02.01**：依赖 06.01.02 的核丛类型，并引用 Rado 独立代表定理。
- **06.02.02**：依赖 06.02.01 的 Hall 判据。
- **06.02.03**：依赖 06.02.02 的前缀判据。
