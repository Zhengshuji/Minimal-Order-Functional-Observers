# 04.04 动态规划与行槽模型

本小节在 04.01–04.03 的右块分解、对偶表示与判据之上，给出行槽模型的计算链：04.04.01 给出基础动态规划，04.04.02 给出压缩动态规划，04.04.03 给出最小阶与行槽空间的恢复链，04.04.04 给出有界行槽模型的位复杂度账本，04.04.05 汇总为行槽模型主定理。

本小节只处理规定行/行槽模型；行满秩与输出独立两个非行槽约定及其阶谱、补行恢复和阶谱计算复杂度见 04.05。

## 文档

- **[04.04.01 基础动态规划](04.04.01_基础动态规划.md)。** 用状态 $(j,u,S)$ 枚举全部可达状态，保留前驱，定义可达维数集合 $\mathcal W$，证明合法路径与可行分裂型的对应及投影维数公式。
- **[04.04.02 压缩动态规划](04.04.02_压缩动态规划.md)。** 证明同层、同累计次数的最大末项支配引理，给出压缩表及压缩动态规划，并证明压缩表保持 $\mathcal W$ 且记录数不超过 $(b+1)(a_\Sigma+1)$。
- **[04.04.03 行槽模型的最小阶与恢复](04.04.03_行槽模型的最小阶与恢复.md)。** 证明超平面限缩、映射矩阵与零化子构造，以及由 DP 分裂型恢复行槽见证的结论；恢复 $R$ 的通用步骤引用 02.05.04。
- **[04.04.04 位复杂度账本](04.04.04_位复杂度账本.md)。** 给出固定型判定的多项式位界、限缩中的持久基高度，以及有界行槽模型 DEC、OPT、指定阶 FIND、最小阶 FIND 的逐阶段位成本。
- **[04.04.05 行槽模型主定理](04.04.05_行槽模型主定理.md)。** 汇总 DEC、OPT、FIND 与有界截断结论，得到显式有理输入下有界行槽问题的确定性多项式位时间主定理。

## 阅读顺序

建议按 04.04.01 → 04.04.02 → 04.04.03 → 04.04.04 → 04.04.05 阅读。04.04.05 是行槽路线的汇总；非行槽约定的阶谱、补行恢复与阶谱计算复杂度转到 04.05。

## 定义表

| 定义处 | 名称 | 内容 |
|---|---|---|
| [04.04.01.1](04.04.01_基础动态规划.md) | 状态 | 三元组 $(j,u,S)$、初始状态 $(0,a_{\max},0)$ 与可达状态 |
| [04.04.01.2](04.04.01_基础动态规划.md) | 前缀判据与允许转移条件 | $\operatorname{prefixOK}$ 与 $\operatorname{Allowed}$ |
| [04.04.01.4](04.04.01_基础动态规划.md) | 可达维数集合 | $\mathcal W$ |
| [04.04.01.5](04.04.01_基础动态规划.md) | 可行分裂型 | 存在满足 $W_0\subseteq W$、核丛分裂型为 $\mathbf e$ 的可行行对空间 $W$ 的非增非负整数列 |
| [04.04.02.2](04.04.02_压缩动态规划.md) | 压缩表 | 每个（列数 $j$，累计次数 $S$）保留末项最大状态的表 $T$ |
| [04.04.03.1](04.04.03_行槽模型的最小阶与恢复.md) | 最小可达维数 | $w_{\min}=\min(\{+\infty\}\cup\mathcal W)$ |
| [04.04.04.1](04.04.04_位复杂度账本.md) | 设定与位长记号 | $\mathcal L$、$n$、$b$、$a_\Sigma$、$H_{\mathrm{init}}$、$B$ |
| [04.04.04.2](04.04.04_位复杂度账本.md) | 固定型判定与高度 | 固定型判定接口、可达维数表与持久高度 |
| [04.04.05.1](04.04.05_行槽模型主定理.md) | 设定与记号 | 行槽模型的 $\mathcal W$、$w_{\min}$ 与 DEC、OPT、FIND |

## 依赖关系

- 04.04.01 使用 04.01.02 的右块指标、04.02.03 的子丛表示与维数公式、04.03.03 的前缀判据及 04.03.05 的前缀轮廓。
- 04.04.02 在 04.04.01 的基础上加入支配与压缩；不引入新的外部前提。
- 04.04.03 的恢复链使用 04.02.01–04.02.04、04.03.01、04.03.03 以及 Section 02 的 02.03.01、02.03.03、02.05.01、02.05.04；其中从给定 $W$ 到 $R$ 的通用恢复由 02.05.04 的 Proposition 3.3 给出。Lean 迁移另使用 04.03.02 的 `HallTight` 通用维数引理。
- 04.04.04 使用 04.03.01–04.03.05 的固定型判定、前缀轮廓和矩阵位界，以及 04.04.01–04.04.03 的计算对象。
- 04.04.05 汇总上述 04.04.01–04.04.04，并引用 04.02.04 的最小阶公式和 01.02.02 的问题定义。

## Lean 迁移状态

04.04.01–04.04.05 的纸面证明已完成。旧 Section06 的 DP、压缩表、最小阶和截断/扫描接口已迁入 `lean/Q1/Section04_KroneckerDynamicProgramming/Subsection04_DynamicProgrammingAndRowSlot/` 的五个 Result，入口已接入新 Section04，且已构建验证；几何桥、超平面限缩与恢复、逐阶段位成本及可计算 lifter 等新增陈述仍未形式化。各文档 §5 的“部分迁移”即指这一状态。

## 文献综述

有理线性代数的逐工具位长界、整数保持消元、精确有理运算和二进制编码约定沿用 02.05 的计算层：Hadamard/伴随矩阵界见 Horn–Johnson [1]，Bareiss 消元见 [2]，有理矩阵算法见 Schrijver [3] 与 Storjohann [4]，输入编码见 Garey–Johnson [5]，多项式与有理数运算背景见 von zur Gathen–Gerhard [6]。04.04.01–04.04.03 与 04.04.05 不引入其他外部标准结果；它们使用的结构定理和判定均由 Section 02–04 的前驱文档给出。

04.04.04 的位复杂度还使用两类外部标准结果：有理系数单变量多项式可在多项式位时间内分解（Lenstra–Lenstra–Lovász [7]），以及独立性查询下的无权拟阵交可在多项式次查询内求最大公共独立集（Bérczi–Király–Yamaguchi–Yokoi [8]）。前者用于有限根上的秩检查，后者用于逐点 Hall 条件与最大紧集的组合判定。

## 参考文献

> 采用 GB/T 7714 格式，按本 Subsection 文献综述首次出现顺序列出。

[1] HORN R A, JOHNSON C R. Matrix Analysis[M]. 2nd ed. Cambridge: Cambridge University Press, 2013.

[2] BAREISS E H. Sylvester's identity and multistep integer-preserving Gaussian elimination[J]. Mathematics of Computation, 1968, 22(103): 565-578. DOI:10.1090/S0025-5718-1968-0226829-0.

[3] SCHRIJVER A. Theory of Linear and Integer Programming[M]. Chichester: John Wiley & Sons, 1986. ISBN 978-0-471-90854-8.

[4] STORJOHANN A. Algorithms for Matrix Canonical Forms[D]. Zurich: ETH Zurich, 2000. URL: https://www.research-collection.ethz.ch/bitstream/handle/20.500.11850/145127/1/eth-24018-01.pdf.

[5] GAREY M R, JOHNSON D S. Computers and Intractability: A Guide to the Theory of NP-Completeness[M]. San Francisco: W. H. Freeman, 1979.

[6] VON ZUR GATHEN J, GERHARD J. Modern Computer Algebra[M]. 3rd ed. Cambridge: Cambridge University Press, 2013.

[7] LENSTRA A K, LENSTRA H W, LOVÁSZ L. Factoring polynomials with rational coefficients[J]. Mathematische Annalen, 1982, 261(4): 515-534. DOI:10.1007/BF01457454.

[8] BÉRCZI K, KIRÁLY T, YAMAGUCHI Y, YOKOI Y. Matroid Intersection under Restricted Oracles[EB/OL]. arXiv:2209.14516, 2022. https://arxiv.org/abs/2209.14516. DOI:10.48550/arXiv.2209.14516.