# 06.03 行槽模型与复杂度

## 本节成果

- **06.03.01 行槽模型的最小阶。** 对指定可行 $W$，
  $$
  q_{\min}(W)=r_0+\dim(W/W_0),
  $$
  整体最小阶
  $$
  q_{\min}=r_0+w_{\min}-s_0,
  $$
  其中 $w_{\min}$ 为 DP 可达维数的最小值。
- **06.03.02 三种阶数约定。** 行槽、行满秩、输出独立三种约定的可行条件不同；行满秩要求 $\operatorname{rank}L=q$，输出独立要求 $\operatorname{rank}[C;L]=p+q$。行满秩与输出独立可能产生阶谱空档。
- **06.03.03 位复杂度账本。** 给出输入、DP、见证构造与位操作的账本，支撑 06.03.04 的复杂度结论。
- **06.03.04 主定理与复杂度状态。** 三种约定下 DEC 属于 P，OPT 属于 FP，最小阶见证构造 $\mathrm{FIND}(q_{\min})$ 属于 FP；一般 $\mathrm{FIND}(q)$ 的位成本仍依赖上游恢复论证。

## 接口

| Result | Lean 模块 | 主要声明 |
|---|---|---|
| 06.03.01 | `lean/Q1/Section06_Kronecker/Subsection03_RowSlotComplexity/R06_03_01_RowSlotOrder/Main.lean` | `union_sup`、`finrank_comap_subtype_of_le`、`finrank_map_mkQ_add`、`finrank_le_map_add_ker`、`finrank_map_le`、`finrank_comap_eq` |
| 06.03.02 | `lean/Q1/Section06_Kronecker/Subsection03_RowSlotComplexity/R06_03_02_RowSlotComplexity/Main.lean` | 三种约定的矩阵层接口 |
| 06.03.03 | `lean/Q1/Section06_Kronecker/Subsection03_RowSlotComplexity/R06_03_03_RowSlotComplexity/Main.lean` | 位预算的抽象接口 |
| 06.03.04 | `lean/Q1/Section06_Kronecker/Subsection03_RowSlotComplexity/R06_03_04_RowSlotComplexity/Main.lean` | 截断引理与主定理接口 |

- 06.03.01 的公式与有界截断已形式化；DP 几何可达维数的接入与见证构造未形式化。
- 06.03.02/03/04 为部分形式化，状态见各自 3.2。

- Subsection Tools：暂无
- Lean 入口：`lean/Q1/Section06_Kronecker/Subsection03_RowSlotComplexity/Main.lean`

## 依赖

- **06.03.01**：依赖 06.01.02 的维数公式与 06.02.03 的 DP。
- **06.03.02**：依赖 06.03.01 的最小阶公式。
- **06.03.03**：依赖 02.04.01 与 03.01.01 的位长界。
- **06.03.04**：依赖 06.03.01–06.03.03。
