# 04.05 非行槽阶数约定

本小节处理行满秩与输出独立两个非行槽阶数约定。04.05.01 刻画两种约定由可达压缩维数集合 $\mathcal W$ 决定的完整阶谱及其空档结构；04.05.02 在以 04.05.01 的阶谱条件为前提下给出补行与见证恢复；04.05.03 分析从显式有理输入计算阶谱的位复杂度。

规定行（row-slot）模型的最小阶、动态规划与主定理见 04.04；模型定义和模型之间的多项式归约见 Section 01。

## 文档

- **[04.05.01 非行槽阶数约定的阶谱](04.05.01_非行槽阶数约定的阶谱.md)。** 给出给定 $\mathcal W$ 下行满秩、输出独立的逐阶条件，把阶谱写成等长整数区间之并，并证明无空档判据、缺失阶公式和阶谱分量长度下界。
- **[04.05.02 非行槽约定的补行与恢复](04.05.02_非行槽约定的补行与恢复.md)。** 在 04.05.01 的阶谱条件成立时，由 $W/W_0$ 的提升行和 $\ker\rho$ 中的补方向构造行满秩或输出独立的见证，并给出不可行情况。
- **[04.05.03 阶谱计算的复杂度](04.05.03_阶谱计算的复杂度.md)。** 用 02.05.01 的秩计算、04.04.04 的动态规划位账本和 04.05.01 的区间公式，给出阶谱计算的确定性多项式位时间界。

## 阅读顺序

建议按 04.05.01 → 04.05.02 → 04.05.03 阅读。04.05.02 和 04.05.03 都以 04.05.01 的阶谱刻画为输入；其中 04.05.02 负责构造，04.05.03 负责复杂度。

## 定义表

| 定义处 | 名称 | 内容 |
|---|---|---|
| [04.05.01.1](04.05.01_非行槽阶数约定的阶谱.md) | 非行槽阶谱 | $\mathcal Q_{\mathrm{full}}$、$\mathcal Q_{\mathrm{io}}$、$Z$、$L_{\mathrm{full}}$、$L_{\mathrm{io}}$ |
| [04.05.02.1](04.05.02_非行槽约定的补行与恢复.md) | 恢复数据 | $W$、$V_0$、$P$、$K$、$w$、$s_0$、$q$ |
| [04.05.03.1](04.05.03_阶谱计算的复杂度.md) | 阶谱计算问题 | 输入 $(A,C,L_0)$ 与输出的两个 $0$-$1$ 阶谱向量 |

## 依赖关系

- 04.05.01 使用 01.03.01 的行满秩/输出独立模型、02.01.01 的 $N$ 与 $M_{\mathrm{pair}}$、02.01.02 的 $\rho$、04.04.01–04.04.03 的 $\mathcal W$ 与可行空间构造；Lean 迁移另使用 04.03.02 的 `HallTight` 通用维数引理。
- 04.05.02 使用 01.03.01 的模型定义与必要条件、02.01.01 的 $\operatorname{row}C\subseteq\ker\rho$、02.03.01 的商空间、04.04.03 的可行空间构造和 04.05.01 的阶谱。
- 04.05.03 使用 01.01.02 的位长约定、02.05.01 的有理线性代数位界、04.03.05 的轮廓、04.04.02/04.04.04 的动态规划位账本和 04.05.01 的阶谱公式。

## Lean 迁移状态

04.05.01–04.05.03 的纸面证明已完成。04.05.01 与 04.05.02 已迁入旧 Section06 的阶约定、提升和 claim5 接口，并补入 04.05.01 的区间并/无空档/缺失阶结构、04.05.02 对给定可行空间的行补全，入口在 `lean/Q1/Section04_KroneckerDynamicProgramming/Subsection05_NonRowSlotOrder/` 下；已构建验证。04.05 的实际 hDims/DP 路径桥、04.05.02 的不可行性反向陈述及 04.05.03 的复杂度陈述仍未迁移。

## 文献综述

04.05.01 与 04.05.02 不引入新的外部标准结果；它们使用的模型定义、秩条件和可行空间结论均来自 Section 01、Section 02 与 04.04。阶谱的等长区间结构是直接由 04.05.01 的区间公式推出的内部结果。

04.05.03 的位复杂度有两部分：秩参数、零空间与有理矩阵运算沿用 02.05 的标准有理代数层；前缀轮廓与压缩动态规划部分复用 04.04.04 的账本。标准有理线性代数的逐工具位长界、整数保持消元和编码约定引用 Horn–Johnson [1]、Bareiss [2]、Schrijver [3]、Storjohann [4]、Garey–Johnson [5] 与 von zur Gathen–Gerhard [6]。04.04.04 的有限根因式分解调用与独立性查询下的拟阵交调用分别来自 Lenstra–Lenstra–Lovász [7] 和 Bérczi–Király–Yamaguchi–Yokoi [8]；这些调用已在该条的位账本中计入，本条不重复证明。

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
