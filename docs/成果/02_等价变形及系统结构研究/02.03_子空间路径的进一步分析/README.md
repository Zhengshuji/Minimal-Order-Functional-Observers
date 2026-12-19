# 02.03 子空间路径的进一步分析

02.01 已经完成子空间路径 $L\to W$ 及投影条件。本小节在这条路径上进一步分析商空间 $W/W_0$、自由行实现、结构维数界与最大可行空间 $W_{\max}$。投影条件、关键变量 $U$ 与 $\pi_1(W)=\pi_2(W)=\pi_\lambda(W)=U$ 已在 02.01.02 给出，本小节不重复其证明。

本小节的通用 $W_{\max}$ 不使用 Kronecker 右块分解；Kronecker 分解与块计数留在 Section 04 的路线中。

## 文档

- **[02.03.01 商空间与自由行实现](02.03.01_商空间与自由行实现.md)。** 定义 $W_0$、相对维数 $t(W)$ 与最小自由行数 $t_{\min}$；证明子空间夹逼与逆向可实现性，并给出从 $W/W_0$ 的基恢复 $R$ 的显式提升。
- **[02.03.02 结构约束与维数界](02.03.02_结构约束与维数界.md)。** 给出 $\dim W\le2\omega$、$\omega+1\le\dim W$、$U\subseteq S$，以及推论 $W\subseteq\mathcal T_{\mathrm{pair}}\cap(S\times S)$。
- **[02.03.03 最大可行空间与全局存在性](02.03.03_最大可行空间与全局存在性.md)。** 证明 $W_{\max}=\rho(\mathcal O)$ 的可行性、最大性与 $W_0\subseteq W_{\max}$ 检验。

## 定义表

| 定义处 | 名称 | 内容 |
|---|---|---|
| [02.03.01.1](02.03.01_商空间与自由行实现.md) | 初始子空间 | $W_0=\operatorname{row}(\rho(L_0))$ |
| [02.03.01.3](02.03.01_商空间与自由行实现.md) | 相对维数 | $t(W)=\dim(W/W_0)$ |
| [02.03.01.4](02.03.01_商空间与自由行实现.md) | 可实现性 | $\rho(\operatorname{row}R)+W_0=W$ |
| [02.03.01.5](02.03.01_商空间与自由行实现.md) | 可行性 | 存在 $R$ 使 $L=[L_0;R]$ 可行且 $\rho(\operatorname{row}L)=W$ |
| [02.03.01.7](02.03.01_商空间与自由行实现.md) | 最小自由行数 | $t_{\min}=q_{\min}-r_0$ |
| [02.03.03.1](02.03.03_最大可行空间与全局存在性.md) | 观测滤过 | $\mathcal O_j,\mathcal O$ |
| [02.03.03.3](02.03.03_最大可行空间与全局存在性.md) | 最大可行候选 | $W_{\max}$ 为最大可行行空间（由 3.4 等于 $\rho(\mathcal O)$） |

## 依赖

- 内部依赖：`02.03.01` 使用 `02.01.02` 的 $\mathcal T_{\mathrm{pair}}$、$\rho$；`02.03.02` 使用 `02.01.02` 的投影条件、`02.02.02` 的 $S$ 与 `02.03.01` 的可行 $W$；`02.03.03` 使用 `02.01.02` 的 $\rho$、投影条件与 `02.03.01` 的 $W_0$、可行 $W$。
- Section01 依赖：`01.01.01` 的数据与观测行空间记号；`01.02.02` 的 $q_{\min}$（仅在定义 $t_{\min}$ 时）。

## 文献综述

线性代数事实参考 Horn–Johnson [1]；子空间几何可参考 Wonham [2] 与 Basile、Marro [3]。商空间 $W/W_0$、子空间夹逼、可实现性与最大可行空间属于子空间几何问题。功能观测器的原始秩条件、存在性及最小阶研究见 Darouach [4]、Fernando、Trinh 和 Jennings [5]、Darouach 和 Fernando [6]，以及 Fernando 的两篇预印本 [7,8]。本条不把这些文献的具体构造作为前提；它把 $W$ 视为 $\rho(\operatorname{row}L)$ 的子空间，以 $W/W_0$ 计算自由行数，并以 $W_{\max}=\rho(\mathcal O)$ 给出所有可行子空间的上界。这是本项目对固定行块问题的结构整理，其中通用 $W_{\max}$ 不使用 Kronecker 右块分解。

## 参考文献

> 采用 GB/T 7714 格式，按本 Subsection 文献综述首次出现顺序列出。

[1] HORN R A, JOHNSON C R. Matrix Analysis[M]. 2nd ed. Cambridge: Cambridge University Press, 2013.

[2] WONHAM W M. Linear multivariable control: a geometric approach[M]. 3rd ed. New York: Springer-Verlag, 1985.

[3] BASILE G, MARRO G. Controlled and conditioned invariants in linear system theory[M]. Englewood Cliffs, NJ: Prentice Hall, 1992.

[4] DAROUACH M. Existence and design of functional observers for linear systems[J]. IEEE Transactions on Automatic Control, 2000, 45(5): 940-943. DOI:10.1109/9.855556.

[5] FERNANDO T L, TRINH H M, JENNINGS L S. Functional observability and the design of minimum order linear functional observers[J]. IEEE Transactions on Automatic Control, 2010, 55(5): 1268-1273. DOI:10.1109/TAC.2010.2042761.

[6] DAROUACH M, FERNANDO T L. On the existence and design of functional observers[J]. IEEE Transactions on Automatic Control, 2020, 65(6): 2751-2759. DOI:10.1109/TAC.2019.2944904.

[7] FERNANDO T. A minimum-order functional observer beyond the Darouach and Luenberger constructions[EB/OL]. (2026-09-27)[2026-12-17]. https://arxiv.org/abs/2609.33615v1.

[8] FERNANDO T. Complete characterization of minimum-order functional observers from Darouach to Luenberger[EB/OL]. (2026-11-30)[2026-12-17]. https://arxiv.org/abs/2609.37992v2.
