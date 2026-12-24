# 01.02 规定行模型与基础问题

本小节只以规定行模型为基准：先定义规定行模型与行槽族，再分解判定、优化与构造问题并给出基础分析。其他目标模型、模型归约与模型提升见 01.03。

## 文档

- **[01.02.01 规定行模型](01.02.01_规定行模型.md)。** 定义规定行模型、可行自由行块集合 $\mathcal F_q^{\mathrm{slot}}$ 以及有界/无界行槽族。
- **[01.02.02 判定、优化与构造问题](01.02.02_判定优化与构造问题.md)。** 定义 $\mathrm{DEC}(q)$、最小可行行数 $\mathrm{MINDEC}$、最小可行阶 $\mathrm{OPT}$、构造问题类 $\mathrm{FIND}$ 与固定行数构造 $\mathrm{FIND}(q)$、最小可行阶构造 $\mathrm{FIND}_{\min}$ 和原问题 $\mathrm{MINFIND}$；证明 $\operatorname{rank}L_0=r_0$ 时 $\mathrm{OPT}=\mathrm{MINDEC}$，以及 $\mathrm{OPT}+\mathrm{FIND}$ 框架的正确性。
- **[01.02.03 行槽可行行数的单调性](01.02.03_行槽可行行数的单调性.md)。** 证明补零行保持秩条件、行数单调性与饱和性、可行行数集合的上射线结构。
- **[01.02.04 窗口内最小可行行数的二分搜索](01.02.04_窗口内最小可行行数的二分搜索.md)。** 给出二分算法，证明正确性、终止性与调用次数界。

## 定义表

> 本小节定义登记为全局级；定义正文见对应文档，本表按类型分组。

### 条件与模型

| 名称 / 记号 | 类别 | 含义 | 定义处 | 适用范围 |
|---|---|---|---|---|
| 规定行模型 | 模型 | 只要求 $(5a)(5b)$ 的 $L=[L_0;R]$ | [01.02.01.1](01.02.01_规定行模型.md) | 全局 |
| 行槽模型（有界/无界） | 模型 | 以 $Q$ 或 $\mathbb Z_{\ge r_0}$ 为参数的规定行模型族 | [01.02.01.2](01.02.01_规定行模型.md) | 全局 |

### 问题

| 问题 / 记号 | 类别 | 含义 | 定义处 | 适用范围 |
|---|---|---|---|---|
| $\mathrm{DEC}(q)$ | 判定问题 | 规定行模型、固定行数的可行性判定 | [01.02.02.1](01.02.02_判定优化与构造问题.md) | 规定行 |
| $\mathrm{OPT}$ | 最优化问题 | 求最小可行观测器阶的问题及最优值 | [01.02.02.3](01.02.02_判定优化与构造问题.md) | 规定行 |
| $\mathrm{FIND}$，$\mathrm{FIND}(q)$，$\bot$ | 构造问题 | 构造问题类、固定行数恢复自由行块及失败符号 | [01.02.02.4](01.02.02_判定优化与构造问题.md) | 规定行 |
| $\mathrm{FIND}_{\min}$ | 构造问题 | 在最小可行阶处恢复自由行块 | [01.02.02.5](01.02.02_判定优化与构造问题.md) | 规定行 |
| $\mathrm{MINFIND}$ | 原问题 | 输出最小阶可行设计及其行数 | [01.02.02.6](01.02.02_判定优化与构造问题.md) | 规定行 |

### 映射与值函数

| 记号 / 名称 | 类别 | 含义 | 定义处 | 适用范围 |
|---|---|---|---|---|
| $\mathrm{MINDEC}$，$q_{\min}$ | 最优化值函数 | 最小可行行数及其记号 | [01.02.02.2](01.02.02_判定优化与构造问题.md) | 规定行 |

## 文献综述

计算复杂性文献把同一问题的判定、优化和搜索（构造）形式区分为不同问题类型：判定问题只要求给出存在性答案，优化问题要求最优值，搜索/函数问题要求返回见证（Garey 与 Johnson [1]；Papadimitriou [2]）。Megiddo 与 Papadimitriou [3] 讨论具有多项式可验证见证的函数问题及其总函数类，区分了最优值计算与见证存在性/构造的复杂性层次。

具体的算法组织框架包括：判定—优化—搜索分层（[1,2]）；使用判定或优化子程序逐步恢复见证的自归约框架（Schnorr [4]）；区分“存在可验证见证”与“可以实际求出见证”的 FNP/TFNP 类（[2,3]）；以及输出解时同时给出可独立检验证书的认证算法（McConnell 等 [5]）。这些框架共同区分“解是否存在”“最优值是多少”和“能否构造解”，本身不把正确性与多项式时间或位复杂度混为一谈。

## 参考文献

> 以下按本 Subsection 文献综述与正文中首次出现顺序列出，采用 GB/T 7714 格式，共 5 条。

[1] GAREY M R, JOHNSON D S. Computers and intractability: a guide to the theory of NP-completeness[M]. San Francisco: W. H. Freeman, 1979.

[2] PAPADIMITRIOU C H. Computational complexity[M]. Reading, MA: Addison-Wesley, 1994.

[3] MEGIDDO N, PAPADIMITRIOU C H. On total functions, existence theorems and computational complexity[J]. Theoretical Computer Science, 1991, 81: 317-324. DOI:10.1016/0304-3975(91)90200-L.

[4] SCHNORR C P. Optimal algorithms for self-reducible problems[C]//Proceedings of the Third International Colloquium on Automata, Languages and Programming. Edinburgh: Edinburgh University Press, 1976: 322-337.

[5] MCCONNELL R M, MEHLHORN K, NÄHER S, SCHWEITZER P. Certifying algorithms[J]. Computer Science Review, 2011, 5(2): 119-161. DOI:10.1016/j.cosrev.2010.09.009.
