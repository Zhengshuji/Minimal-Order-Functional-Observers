# 01.03 其他目标模型与归约

本小节在 01.02 的规定行模型与基础问题之上，引入其他目标模型，建立模型等价与归约，并讨论模型问题的上标、前端与后端。最终目标是说明其他目标模型的原问题可以归约到规定行模型上求解，再把结果送回原模型。

## 文档

- **[01.03.01 其他目标模型](01.03.01_其他目标模型.md)。** 定义零自由行、全自由、行满秩和输出独立模型，给出模型上标集与可行集，并证明行满秩、输出独立模型的必要条件。
- **[01.03.02 模型关系与规约](01.03.02_模型关系与规约.md)。** 定义模型的多项式时间归约与等价；证明输出独立与扩充行满秩模型、行满秩与规定行模型的等价，以及模型归约的基本关系。
- **[01.03.03 模型问题的上标与前后端](01.03.03_模型问题的上标与前后端.md)。** 定义模型自身的判定、优化、最优构造与原问题；通过模型前端和后端给出计算关系，并证明最小行数、最小阶与 OPT+FIND 框架的模型提升。

## 定义表

> 本小节定义登记为全局级；定义正文见对应文档，本表按类型分组。

### 条件与模型

| 名称 / 记号 | 类别 | 含义 | 定义处 | 适用范围 |
|---|---|---|---|---|
| 零自由行模型 | 模型 | $r=0$，$L=L_0$ | [01.03.01.1](01.03.01_其他目标模型.md) | 全局 |
| 全自由模型 | 模型 | $r_0=0$，$L=R$ | [01.03.01.2](01.03.01_其他目标模型.md) | 全局 |
| 行满秩模型 | 模型 | 规定行模型加 $\operatorname{rank}L=q$ | [01.03.01.4](01.03.01_其他目标模型.md) | 全局 |
| 输出独立模型 | 模型 | 规定行模型加 $\operatorname{rank}[C;L]=\operatorname{rank}C+q$ | [01.03.01.6](01.03.01_其他目标模型.md) | 全局 |
| 模型的多项式时间归约与等价 | 关系 | 实例变换与解变换均为多项式时间的模型归约/等价 | [01.03.02.2](01.03.02_模型关系与规约.md) | 全局 |

### 记号与集合

| 记号 / 名称 | 类别 | 含义 | 定义处 | 适用范围 |
|---|---|---|---|---|
| $\mathsf{Mod}$ | 集合 | 模型上标集 $\{\mathrm{slot},\mathrm{full},\mathrm{io}\}$ | [01.03.01.9](01.03.01_其他目标模型.md) | 全局 |
| $\mu$ | 记号 | 模型上标 $\mu\in\mathsf{Mod}$；无上标时默认 $\mu=\mathrm{slot}$ | [01.03.01.9](01.03.01_其他目标模型.md) | 全局 |
| $\mathcal F_q^{\mathrm{slot}},\mathcal F_q^{\mathrm{full}},\mathcal F_q^{\mathrm{io}}$ | 集合 | 三种主要模型的可行自由行块集合 | [01.03.01.9](01.03.01_其他目标模型.md) | 全局 |

### 问题

| 问题 / 记号 | 类别 | 含义 | 定义处 | 适用范围 |
|---|---|---|---|---|
| $\mathrm{DEC}^{\mu}(q)$，$\mathrm{FIND}^{\mu}(q)$ | 固定行数模型问题 | 按模型 $\mu$ 的可行集直接定义；无一般前后端归约 | [01.03.03.2](01.03.03_模型问题的上标与前后端.md) | 模型 $\mu$ |
| $\mathrm{MINDEC}^{\mu}$，$\mathrm{OPT}^{\mu}$，$\mathrm{FIND}_{\min}^{\mu}$ | 模型上标优化/最优构造问题 | 模型原生定义；前端/后端用于计算 | [01.03.03.3](01.03.03_模型问题的上标与前后端.md) | 模型 $\mu$ |
| $\mathrm{MINFIND}^{\mu}$ | 模型原问题 | 目标模型为 $\mu$ 的原问题 | [01.03.03.4](01.03.03_模型问题的上标与前后端.md) | 模型 $\mu$ |

### 映射与值函数

| 记号 / 名称 | 类别 | 含义 | 定义处 | 适用范围 |
|---|---|---|---|---|
| $\Phi_\mu$，$\Psi_\mu$，$\delta_\mu$ | 模型前端/后端 | 模型等价的实例前端、解后端与行数偏移 | [01.03.03.1](01.03.03_模型问题的上标与前后端.md) | 模型 $\mu$ |


## 文献综述

最小阶功能观测器文献所使用的“目标”并不统一。Luenberger 的经典状态观测器 [1,2] 以完整状态（或利用测量后剩余的未测状态）为估计对象，测量输出直接用于降阶，完全能观时阶为 $n-p$。Darouach [3] 以给定的功能矩阵 $Lx$ 为目标，其阶等于待估向量的维数；该文不引入额外的辅助功能行。Fernando、Trinh 和 Jennings [4] 仍以给定功能为目标，其最小阶构造在后续文献中被描述为寻找满足 $\operatorname{row}(F_0)\supseteq\operatorname{row}(F)$ 的最小阶矩阵 $F_0$（见 Montanari 等 [5] 第 IV 节）；Jennings、Fernando 和 Trinh [6] 与 Darouach 和 Fernando [7] 继续在该固定目标框架下讨论存在性与设计。

Fernando 的两篇预印本对扩充矩阵的取法也不同。[8] 把给定目标矩阵 $L$ 增广为
$$
\mathcal L=\begin{bmatrix}L\\R\end{bmatrix},
$$
并最小化 $\operatorname{rank}\mathcal L$；其标准设定假设 $C$ 与 $L$ 行满秩且 $\operatorname{rank}[L;C]=r+p$，因此目标行是扩充矩阵的一部分，且已排除属于 $\operatorname{row}C$ 的目标分量。[9] 则对给定目标 $L$ 引入一般的 $q$ 行扩充矩阵 $\mathcal L$，只要求
$$
\operatorname{row}L\subseteq\operatorname{row}\begin{bmatrix}C\\\mathcal L\end{bmatrix},
\qquad
\operatorname{rank}\begin{bmatrix}C\\\mathcal L\end{bmatrix}=p+q,
$$
并假设 $\operatorname{rank}C=p$、$\operatorname{rank}[C;L]=p+r$，即先排除 $L$ 中属于 $\operatorname{row}C$ 的分量；此时 $q$ 是扩充矩阵相对于 $C$ 的有效阶，目标 $L$ 不要求是 $\mathcal L$ 的行子矩阵。

因此，上述文献中的目标至少有“完整状态”“给定功能矩阵”“包含给定功能的扩充功能矩阵”几种；阶的计数也取决于是否把目标行放入扩充矩阵、是否先消去测量分量以及是否假设 $C$ 与 $L$ 行满秩。这些文献的“最小阶”数值不能脱离其目标定义与计数约定直接比较。

## 参考文献

> 采用 GB/T 7714 格式。

[1] LUENBERGER D G. Observing the state of a linear system[J]. IEEE Transactions on Military Electronics, 1964, 8(2): 74-80. DOI:10.1109/TME.1964.4323124.

[2] LUENBERGER D G. Observers for multivariable systems[J]. IEEE Transactions on Automatic Control, 1966, 11(2): 190-197. DOI:10.1109/TAC.1966.1098323.

[3] DAROUACH M. Existence and design of functional observers for linear systems[J]. IEEE Transactions on Automatic Control, 2000, 45(5): 940-943. DOI:10.1109/9.855556.

[4] FERNANDO T L, TRINH H M, JENNINGS L S. Functional observability and the design of minimum order linear functional observers[J]. IEEE Transactions on Automatic Control, 2010, 55(5): 1268-1273. DOI:10.1109/TAC.2010.2042761.

[5] MONTANARI A N, DUAN C, AGUIRRE L A, MOTTER A E. Functional observability and target state estimation in large-scale networks[J]. Proceedings of the National Academy of Sciences, 2022, 119(1): e2113750119. DOI:10.1073/pnas.2113750119.

[6] JENNINGS L S, FERNANDO T L, TRINH H M. Existence conditions for functional observability from an eigenspace perspective[J]. IEEE Transactions on Automatic Control, 2011, 56(12): 2957-2961.

[7] DAROUACH M, FERNANDO T L. On the existence and design of functional observers[J]. IEEE Transactions on Automatic Control, 2020, 65(6): 2751-2759. DOI:10.1109/TAC.2019.2944904.

[8] FERNANDO T. A minimum-order functional observer beyond the Darouach and Luenberger constructions[EB/OL]. (2026-09-27)[2026-12-17]. https://arxiv.org/abs/2609.33615v1.

[9] FERNANDO T. Complete characterization of minimum-order functional observers from Darouach to Luenberger[EB/OL]. (2026-11-30)[2026-12-17]. https://arxiv.org/abs/2609.37992v2.
