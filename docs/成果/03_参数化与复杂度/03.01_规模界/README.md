# 03.01 规模界

## 本节成果

输入、压缩数据及共同分母的位长界见 02.04.02。

- **03.01.02 固定阶判定系统的系数位长界。** 固定阶算法层：极大子式、窗口 Gram 与联合线性系统的整数化，得到 $\beta_\Phi\le240q\,n^5\mathcal L$。
- **03.01.03 零自由行系统的规模与位复杂度。** 精确计算层：$(R0)$ 的未知量/方程计数、系数与中间量位长，$T_{R0}=O(n^{21}\mathcal L^2)$。
- **03.01.04 固定参数 Grassmann 图表的系数位长界。** 参数化算法层：$E_0,E_Q$ 的显式构造与图卡系统，得到 $\beta_\Psi\le56n^3\mathcal L$。

## 核心结论汇总

| 研究对象 | 主要界 | 对应成果 |
|---|---|---|
| 固定阶系统 | $\beta_\Phi\le240q\,n^5\mathcal L$ | 03.01.02 |
| 零自由行系统 | $T_{R0}=O(n^{21}\mathcal L^2)$ | 03.01.03 |
| Grassmann 图卡系统 | $\beta_\Psi\le56n^3\mathcal L$ | 03.01.04 |

## 接口

| Result | Lean 模块 | 主要声明 |
|---|---|---|
| 03.01.02 | —（沿用 R03_01_01 统一模块） | `gramEntry_bitLen_le_of_rows`、`ratPencil_minor_coeff_eq_div`、`fixedPivotBeta_of_expansion` |
| 03.01.03 | —（沿用 R03_01_01 统一模块） | `unknown_count_le`、`equation_count_le`、`tau1_le`、`Mtau1_le`、`ops_cube`、`bit_ops_le` |
| 03.01.04 | —（沿用 R03_01_01 统一模块） | `grassmannBeta_of_expansion`、`explicit_chart_constants` |

- Proposition 1 的纸面显式界已给出；端到端"实际 chart 基 → 整系数系统"的 Lean 装配仍待完成。

- Subsection Tools：暂无
- Lean 入口：`lean/Q1/Section03_ParametricComplexity/Subsection01_SizeBounds/Main.lean`

## 依赖

- **03.01.02**：依赖 02.04.02 的压缩数据与共同分母，以及 02.02.03 的 Gram 系数恒等式。
- **03.01.03**：依赖 02.04.02 的 $X,G$ 位长，以及 02.03.01 的 $(R0)$ 定义。
- **03.01.04**：依赖 02.04.02 的 $\widehat M,\widehat W_0$、02.04.01 的补基构造与 02.02.03 的窗口 Gram 恒等式。
- **后继**：03.02.01 用 $\beta_\Phi$；03.03.01 用 $\beta_\Psi$；03.01.03 暂不接 03.03.02。
- 全局输入为 $A,C,L_0$；全局记号以 `docs/全局定义表.md` 为准。
