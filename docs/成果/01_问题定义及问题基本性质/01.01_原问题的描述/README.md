# 01.01 原问题的描述

本小节描述原始问题及其输入：系统数据和秩条件、功能可观测性、可行设计与行数区间、观测器阶，以及复杂度分析使用的输入位长约定。

## 文档

- **[01.01.01 系统模型与可行设计](01.01.01_系统模型与可行设计.md)。** 给出 Darouach 功能观测器的两条秩条件、可行集 $\mathcal F_q$、最小可行行数 $q_{\min}$、行数区间 $(q^-,q^+,Q)$、观测器阶与阶谱、功能可观测性及其对可行扩充存在性的保证，以及阶与行数的基本关系。
- **[01.01.02 输入编码与位长约定](01.01.02_输入编码与位长约定.md)。** 分别定义总位长 $\operatorname{bits}$ 与最大分量位长 $\operatorname{Bits}$，定义有理输入尺度 $\mathcal L,\mathcal L_{\mathrm{in}}$，给出位长比较 Claim，并定义基本整数运算的位成本接口 $\operatorname{Add},\operatorname{Sub},\operatorname{Mul},\operatorname{Div}$。

## 定义表

> 本小节定义均登记为全局级（问题层）；定义正文见对应文档，本表按类型分组。

### 变量、对象与集合

| 记号 / 名称 | 类别 | 含义 | 定义处 | 适用范围 |
|---|---|---|---|---|
| $n,p,r_0$ | 变量 | 状态维数、输出行数、固定行数 | [01.01.01.1](01.01.01_系统模型与可行设计.md) | 全局 |
| $A,C,L_0$ | 矩阵变量 | 系统矩阵、输出矩阵、固定观测器行块 | [01.01.01.1](01.01.01_系统模型与可行设计.md) | 全局 |
| $R,r,q,L$ | 变量/对象 | 自由行块、自由行数、总行数、完整观测器行块 | [01.01.01.1](01.01.01_系统模型与可行设计.md) | 全局 |
| $q^-,q^+,Q$ | 参数/集合 | 有界行数区间端点及区间 | [01.01.01.4](01.01.01_系统模型与可行设计.md) | 全局 |
| $\mathcal F_q$ | 集合 | 行数为 $q$ 的可行自由行块集合 | [01.01.01.3](01.01.01_系统模型与可行设计.md) | 全局 |
| $\mathcal Q_{\mathrm{feas}}$ | 集合 | 可行行数集合 | [01.01.01.3](01.01.01_系统模型与可行设计.md) | 全局 |
| $q_{\min},R_{\min}$ | 量/见证 | 最小可行行数及其一个见证 | [01.01.01.3](01.01.01_系统模型与可行设计.md) | 全局 |
| $\Sigma$ | 集合 | 阶谱 | [01.01.01.5](01.01.01_系统模型与可行设计.md) | 全局 |
| $\mathcal O_C$ | 子空间 | 可观测行空间 $\operatorname{row}[C;CA;\dots;CA^{n-1}]$ | [01.01.01.6](01.01.01_系统模型与可行设计.md) | 全局 |
| $n_0$ | 整数 | $\dim\mathcal O_C$ | [01.01.01.6](01.01.01_系统模型与可行设计.md) | 全局 |
| $\mathcal L,\mathcal L_{\mathrm{in}}$ | 尺度/量 | 有理输入的总位长与最大分量位长 | [01.01.02.3](01.01.02_输入编码与位长约定.md) | 全局 |

### 映射与记号

| 记号 / 名称 | 类别 | 含义 | 定义处 | 适用范围 |
|---|---|---|---|---|
| $\operatorname{ord}(L)$ | 映射 | 观测器阶 $\operatorname{rank}L$ | [01.01.01.5](01.01.01_系统模型与可行设计.md) | 全局 |
| $\operatorname{bits}$ | 映射 | 各类离散数据的总位长（整数、有理数、矩阵、多组数据、共同分母、多项式） | [01.01.02.1](01.01.02_输入编码与位长约定.md) | 全局 |
| $\operatorname{Bits}$ | 映射 | 各类离散数据的最大分量位长 | [01.01.02.2](01.01.02_输入编码与位长约定.md) | 全局 |
| $\operatorname{Add},\operatorname{Sub},\operatorname{Mul},\operatorname{Div}$ | 映射 | 基本整数运算的位成本接口 | [01.01.02.6](01.01.02_输入编码与位长约定.md) | 全局 |

### 条件

| 名称 / 记号 | 类别 | 含义 | 定义处 | 适用范围 |
|---|---|---|---|---|
| $(5a),(5b)$ | 条件 | 两条秩条件 | [01.01.01.2](01.01.01_系统模型与可行设计.md) | 全局 |
| 功能可观测性 | 条件 | $\operatorname{row}L_0\subseteq\mathcal O_C$ | [01.01.01.6](01.01.01_系统模型与可行设计.md) | 全局 |

## 文献综述

功能观测器的文献背景主要围绕“目标是什么、阶如何计”展开。Darouach [1] 建立了固定功能目标的 Darouach 功能观测器存在性秩条件；01.01.01 中记作 $(5a)(5b)$ 的两条秩条件即其形式。Luenberger [2,3] 的状态观测器以完整状态（或利用测量后剩余的未测状态）为估计对象，测量输出直接用于降阶，完全能观时阶为 $n-p$；这与 Darouach 的固定功能目标不同。

功能可观测性与存在性理论由 Fernando、Trinh 和 Jennings [4]、Jennings、Fernando 和 Trinh [5] 以及 Darouach 和 Fernando [6-8] 发展。对目标 $(A,C,L_0)$，功能可观测性可写为
$$
\operatorname{row}L_0\subseteq\mathcal O_C,
\qquad
\mathcal O_C=\operatorname{row}[C;CA;\dots;CA^{n-1}].
$$
在上述工作上，目标功能可观测是固定功能观测器存在的条件；若目标不功能可观测，其不可观分量不能仅靠增加辅助行恢复。Fernando 的两篇预印本 [9,10] 用功能可观测指数给出代数允许的最低阶 $q_0=\sum_j\eta_j$，并刻画达到该阶的完整扩充族；在功能可观测假设下，[10] 给出以 $q_0$ 与 $n_0-p$ 为端点的阶范围，并逐阶刻画代数条件与谱条件。两篇预印本对扩充矩阵的取法不同：[9] 取 $\mathcal L=[L;R]$ 并最小化 $\operatorname{rank}\mathcal L$，[10] 仅要求 $\operatorname{row}L\subseteq\operatorname{row}[C;\mathcal L]$、$\operatorname{rank}[C;\mathcal L]=p+q$，并以 $q$ 计阶。

复杂度与位长方面，Garey 与 Johnson [11]、Papadimitriou [12] 把输入的二进制编码长度作为基本度量；对同一数值问题，二进制编码与一元编码的输入长度可以相差指数，因此精确算法的代价不能只用算术操作次数衡量。位复杂度的计算约定以及整数、有理数和多项式的位长见 von zur Gathen 与 Gerhard [13]。实代数判定方面，Renegar [14] 与 Basu、Pollack、Roy [15] 的框架以变量数、多项式数、次数和整系数位长为输入给出位复杂度界。整数乘法的位复杂度依赖于具体算法：逐位乘法为 $O(b^2)$，Karatsuba–Ofman [16] 给出 $O(b^{\log_2 3})$，Schönhage–Strassen [17] 给出 $O(b\log b\log\log b)$；这些差异说明复杂度估计不能默认某一种乘法实现。

## 参考文献

> 以下按本 Subsection 文献综述与正文中首次出现顺序列出，采用 GB/T 7714 格式，共 17 条。

[1] DAROUACH M. Existence and design of functional observers for linear systems[J]. IEEE Transactions on Automatic Control, 2000, 45(5): 940-943. DOI:10.1109/9.855556.

[2] LUENBERGER D G. Observing the state of a linear system[J]. IEEE Transactions on Military Electronics, 1964, 8(2): 74-80. DOI:10.1109/TME.1964.4323124.

[3] LUENBERGER D G. Observers for multivariable systems[J]. IEEE Transactions on Automatic Control, 1966, 11(2): 190-197. DOI:10.1109/TAC.1966.1098323.

[4] FERNANDO T L, TRINH H M, JENNINGS L S. Functional observability and the design of minimum order linear functional observers[J]. IEEE Transactions on Automatic Control, 2010, 55(5): 1268-1273. DOI:10.1109/TAC.2010.2042761.

[5] JENNINGS L S, FERNANDO T L, TRINH H M. Existence conditions for functional observability from an eigenspace perspective[J]. IEEE Transactions on Automatic Control, 2011, 56(12): 2957-2961.

[6] DAROUACH M, FERNANDO T L. On the existence and design of functional observers[J]. IEEE Transactions on Automatic Control, 2020, 65(6): 2751-2759. DOI:10.1109/TAC.2019.2944904.

[7] DAROUACH M, FERNANDO T L. Functional detectability and asymptotic functional observer design[J]. IEEE Transactions on Automatic Control, 2023, 68(2): 975-990. DOI:10.1109/TAC.2022.3151732.

[8] DAROUACH M, FERNANDO T L. On functional observability and functional observer design[J]. Automatica, 2025, 173: 112115. DOI:10.1016/j.automatica.2025.112115.

[9] FERNANDO T. A minimum-order functional observer beyond the Darouach and Luenberger constructions[EB/OL]. (2026-09-27)[2026-12-17]. https://arxiv.org/abs/2609.33615v1.

[10] FERNANDO T. Complete characterization of minimum-order functional observers from Darouach to Luenberger[EB/OL]. (2026-11-30)[2026-12-17]. https://arxiv.org/abs/2609.37992v2.

[11] GAREY M R, JOHNSON D S. Computers and intractability: a guide to the theory of NP-completeness[M]. San Francisco: W. H. Freeman, 1979.

[12] PAPADIMITRIOU C H. Computational complexity[M]. Reading, MA: Addison-Wesley, 1994.

[13] VON ZUR GATHEN J, GERHARD J. Modern computer algebra[M]. 3rd ed. Cambridge: Cambridge University Press, 2013.

[14] RENEGAR J. On the computational complexity and geometry of the first-order theory of the reals. Part I[J]. Journal of Symbolic Computation, 1992, 13(3): 255-299. DOI:10.1016/S0747-7171(10)80003-3.

[15] BASU S, POLLACK R, ROY M F. Algorithms in real algebraic geometry[M]. Berlin: Springer, 2003. DOI:10.1007/978-3-662-05355-3.

[16] KARATSUBA A, OFMAN Y. Multiplication of many-digital numbers by automatic computers[J]. Doklady Akademii Nauk SSSR, 1962, 145(2): 293-294.

[17] SCHÖNHAGE A, STRASSEN V. Schnelle Multiplikation großer Zahlen[J]. Computing, 1971, 7(3-4): 281-292. DOI:10.1007/BF02242355.
