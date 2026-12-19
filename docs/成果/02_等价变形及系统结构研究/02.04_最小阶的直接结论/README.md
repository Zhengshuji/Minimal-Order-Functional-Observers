# 02.04 原问题最小阶的直接结论

本小节把最小阶阈值与谱下界放在一起。它们不是某条算法路线的中间分析，而是直接面向原问题的行数/阶数上下界：02.04.01 给出阈值与结构上界，02.04.02 给出谱下界以及下界取到时的紧性判据。

## 文档

- **[02.04.01 最小阶阈值与结构上界](02.04.01_最小阶阈值与结构上界.md)。** 证明 $t_{\min}\le2\ell$、饱和阈值与 $\mathrm{DEC}(r_0+r)\iff t_{\min}\le r$；Section 01 已给出的可行行数上射线不在此重复。
- **[02.04.02 谱下界与紧性](02.04.02_谱下界与紧性.md)。** 证明 $a\le\omega\le s_0+t-1$ 与 $q_{\min}\ge r_0+\max(0,a-s_0+1)$，并给出下界取到的紧性命题与图扩张判据。

## 定义表

| 定义处 | 名称 | 内容 |
|---|---|---|
| [02.04.01.1](02.04.01_最小阶阈值与结构上界.md) | 目标维数 $m$ | $m=\dim(W_{\max}/W_0)=t(W_{\max})$（可行时；否则 $+\infty$） |
| [02.04.02.1](02.04.02_谱下界与紧性.md) | 规定行投影与目标空间 | $\mathcal U_0,\mathcal V_0,E,a,s_0$ |
| [02.04.02.6](02.04.02_谱下界与紧性.md) | 图扩张 | $W(G,b)$ |

## 依赖

- 内部依赖：`02.04.01` 使用 `02.01.02`、`02.02.02`、`02.03.01`、`02.03.02`、`02.03.03`；`02.04.02` 使用 `02.01.01`、`02.01.02`、`02.03.01`、`02.03.02`。
- Section01 依赖：`01.01.01`、`01.02.02` 与 `01.02.03`。

## 文献综述

文献中的最小阶研究主要给出存在性、阶上下界或完整参数化：Darouach [1] 给出固定功能目标的存在性秩条件；Fernando、Trinh 和 Jennings [2] 与 Fernando 的两篇预印本 [3,4] 讨论功能可观测性、最小阶、阶范围以及达到该阶的扩充族。后续 Darouach–Fernando 等工作见 Section 01 的文献综述。本节不重复这些构造论证；它在已经得到的 $(5a)(5b)$ 与商空间结构上给出谱下界和紧性判据。线性代数与图表示的标准事实参考 Horn–Johnson [5]。

## 参考文献

> 采用 GB/T 7714 格式，按本 Subsection 文献综述首次出现顺序列出。

[1] DAROUACH M. Existence and design of functional observers for linear systems[J]. IEEE Transactions on Automatic Control, 2000, 45(5): 940-943. DOI:10.1109/9.855556.

[2] FERNANDO T L, TRINH H M, JENNINGS L S. Functional observability and the design of minimum order linear functional observers[J]. IEEE Transactions on Automatic Control, 2010, 55(5): 1268-1273. DOI:10.1109/TAC.2010.2042761.

[3] FERNANDO T. A minimum-order functional observer beyond the Darouach and Luenberger constructions[EB/OL]. (2026-09-27)[2026-12-17]. https://arxiv.org/abs/2609.33615v1.

[4] FERNANDO T. Complete characterization of minimum-order functional observers from Darouach to Luenberger[EB/OL]. (2026-11-30)[2026-12-17]. https://arxiv.org/abs/2609.37992v2.

[5] HORN R A, JOHNSON C R. Matrix Analysis[M]. 2nd ed. Cambridge: Cambridge University Press, 2013.
