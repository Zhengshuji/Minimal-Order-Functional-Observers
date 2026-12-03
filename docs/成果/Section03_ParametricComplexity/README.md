# Section03_ParametricComplexity 参数化与复杂度

Section 03 汇总：以阶数 $q$ 与输入位长 $\beta$ 为参数的规模界、固定阶多项式判定，以及参数化与存在论复杂度。

| Subsection | 主题 | Result |
|---|---|---|
| Subsection01_SizeBounds | 规模界 | 03.01.01 |
| Subsection02_FixedOrder | 固定阶多项式判定 | 03.02.01 |
| Subsection03_Parametric | 参数化与存在论 | 03.03.01、03.03.02 |

- Section Tools：暂无
- Lean 入口：`lean/Q1/Section03_ParametricComplexity/Main.lean`

## 主要内容

Section 03 给出复杂度的参数化账本。03.01 估计系数与中间量的位长（结论 20）并逐项核算输入数据、压缩数据、零自由行数据与固定阶系统的规模（结论 28–31）。03.02 给出固定阶判定的多项式时间上界（结论 21，Theorem 1）。03.03 给出以 $q$ 为参数的 FPT 上界（结论 22，Theorem 2）以及存在论实数归属下的判定时间界（结论 26/27，Theorem 5）。

## 符号约定（本 Section 内统一）

| 符号 | 含义 | 定义处 |
|---|---|---|
| $q$ | 阶数参数 | 03.01.01 的附录 A |
| $\beta$ | 输入位长（规模参数） | 03.01.01 |
| $\operatorname{bitLen}$ | 有理数/矩阵元素的位长 | 03.01.01 |
| $n,p,r_0$ | 矩阵维数与固定行数 | 03.01.01 的附录 A |
| $O(\cdot)$ | 位运算复杂度上界 | 03.02.01 |
| FPT | 以 $q$ 为参数的固定参数可解 | 03.03.01 |

## Subsection 摘要

- **Subsection01_SizeBounds**（规模界）：结论 20 给出系数规模 $\beta\le 240\,q\,n^5L$ 型估计；结论 28–31 逐项核算输入、压缩、零自由行与固定阶系统的位长。
- **Subsection02_FixedOrder**（固定阶多项式判定）：结论 21（Theorem 1）给出固定 $q$ 时判定问题的多项式时间算法与上界。
- **Subsection03_Parametric**（参数化与存在论）：结论 22（Theorem 2）给出以 $q$ 为参数的 FPT 上界；结论 26/27（Theorem 5）给出存在论实数归属情形下的判定时间界。

## 与其他 Section 的关系

| 方向 | 关系 |
|---|---|
| 前驱 | Section02（秩一致判据、窗口矩阵、位长界） |
| 后继 | Section04（最小阶判定接口使用本 Section 的复杂度结论） |
| 被依赖的接口 | `chart_count_le`、`exp_compose`、`PivotChartData`、`PivotFactorization` |
