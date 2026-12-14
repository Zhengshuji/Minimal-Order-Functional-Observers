# 06.02 组合判据与动态规划

## 本节成果

- **06.02.01 固定分裂型的选列判据。** 固定分裂型 $(e_j)$ 后，存在处处独立的列，当且仅当逐点 Hall 条件成立，且最大紧集 $B$ 的一般独立代表处处独立。紧集对并与交封闭，故最大紧集存在且唯一。
- **06.02.02 前缀判据。** 在嵌套允许空间下，紧集只能是前缀，判据化为对每个前缀
  $$
  c(e_j)\ge j,\qquad
  g(e_j)=j\ \Longrightarrow\ \sum_{i\le j}e_i=D_{\det}(e_j).
  $$
- **06.02.03 饱和化次数与商环秩公式。** 固定次数 $e$ 的允许空间由标架 $B_e$ 生成饱和像 $K_e$，其行列式次数满足
  $$
  D_{\det}(e)=g(e)e+\deg\delta_e+v_{\infty,e},
  $$
  其中 $\deg\delta_e$ 与 $v_{\infty,e}$ 由商环秩公式给出。
- **06.02.04 前缀轮廓的精确计算。** 给定允许截面的两张图，可在多项式位时间内计算 $c(e)$、$g(e)$、$D_{\det}(e)$。
- **06.02.05 动态规划与状态压缩。** 状态为 $(j,u,S)$；同状态可合并，最大末项压缩保留全部可达维数。

## 接口

| Result | Lean 模块 | 主要声明 |
|---|---|---|
| 06.02.01 | `lean/Q1/Section06_Kronecker/Subsection02_Combinatorics/R06_02_01_ColumnSelection/Main.lean` | `tight_union`、`tight_inter`、`hall_sup_of_tight` |
| 06.02.02 | `lean/Q1/Section06_Kronecker/Subsection02_Combinatorics/R06_02_02_PrefixCriterion/Main.lean` | `sup_eq_min`、`hall_iff_prefix`、`hall_iff_prefix_columns` |
| 06.02.05 | `lean/Q1/Section06_Kronecker/Subsection02_Combinatorics/R06_02_03_Combinatorics/Main.lean` | DP 数值层与压缩相关声明 |

- 06.02.01/02 的组合与关联消元已形式化，覆盖前提仍待从右块标架证明。
- 06.02.05 的 DP 数值层已形式化；06.02.03/04 的 Smith/截断、前缀轮廓与 06.01.03 的输入构造未形式化。

- Subsection Tools：暂无
- Lean 入口：`lean/Q1/Section06_Kronecker/Subsection02_Combinatorics/Main.lean`

## 依赖

- **06.02.01**：依赖 06.01.02 的核丛类型，并引用 Rado 独立代表定理。
- **06.02.02**：依赖 06.02.01 的 Hall 判据。
- **06.02.03**：依赖 06.02.02 的 $D_{\det}$ 定义。
- **06.02.04**：依赖 06.02.02、06.02.03 与 06.01.03。
- **06.02.05**：依赖 06.02.02 与 06.02.04 的前缀轮廓。
