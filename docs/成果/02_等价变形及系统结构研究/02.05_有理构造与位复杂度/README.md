# 02.05 有理构造与位复杂度

本小节是 Section 02 的有理计算层：它不改变 02.01–02.04 的结构层对象，只研究这些对象的有理构造、位长与位操作代价。计算以有理输入 $(A,C,L_0)$ 为起点，区分系统预处理、候选数据相关的条件构造/恢复、以及候选输出到原问题解的复杂度传递。

位长沿用 01.01.02 的 $\operatorname{bits}$ 与 $\operatorname{Bits}$ 约定。所有基均取有理行基；02.02.02 的目标空间基 $B_S$ 是 $\ell\times k$ 行基，不再要求为可逆方阵。

## 文档

- **[02.05.01 有理线性代数的基本构造与位长界](02.05.01_有理线性代数的基本构造与位长界.md)。** 行基、核基、秩分解、内逆、补基、子空间运算、商空间基与线性方程组的逐工具位长表和统一汇总界。
- **[02.05.02 系统结构数据的构造与位复杂度](02.05.02_系统结构数据的构造与位复杂度.md)。** 只从 $(A,C,L_0)$ 构造 $N,AN,H_0,H_{A,0},M_{\mathrm{pair}},M_{\mathrm{pair}}^{-},S,B_S,\mathcal T_{\mathrm{pair}},W_0,W_{\max}$ 等系统数据，给出逐对象的位长表，并给出 $W_0\subseteq W_{\max}$ 的输入预检验。
- **[02.05.03 矩阵路径的压缩与恢复复杂度](02.05.03_矩阵路径的压缩与恢复复杂度.md)。** 给定候选 $L$ 或 $(X,G,T)$ 时，压缩与恢复的条件位复杂度。
- **[02.05.04 子空间路径的构造与恢复复杂度](02.05.04_子空间路径的构造与恢复复杂度.md)。** 给定有理子空间基 $B_W$ 时，包含检验、商空间和自由行恢复的条件位复杂度。
- **[02.05.05 计算归约与复杂度传递](02.05.05_计算归约与复杂度传递.md)。** 条件性的原问题恢复代价与最小阶候选传递；不证明小位长候选的存在性。

## 定义表

| 定义处 | 名称 | 内容 |
|---|---|---|
| [02.05.01.1](02.05.01_有理线性代数的基本构造与位长界.md) | 规范工具 | 行基、核基、秩分解、内逆、补基、子空间运算、商空间基与线性方程组接口 |
| [02.05.02.1](02.05.02_系统结构数据的构造与位复杂度.md) | 系统结构数据 | $N,AN,H_0,H_{A,0},M_{\mathrm{pair}},M_{\mathrm{pair}}^{-},S,B_S,\mathcal T_{\mathrm{pair}},W_0,W_{\max}$ |
| [02.05.04.1](02.05.04_子空间路径的构造与恢复复杂度.md) | 子空间基的位长 | $\operatorname{bits}(W):=\operatorname{bits}(B_W)$ |

## 依赖

- 02.05.01 只使用 01.01.02 的位长记号。
- 02.05.02 使用 02.05.01 和 02.01–02.03 的系统数据定义。
- 02.05.03、02.05.04 使用 02.05.02 的预处理数据，并分别使用 02.02、02.03 的恢复接口。
- 02.05.05 使用 02.05.03、02.05.04 的条件恢复界和 02.04.01 的最小阶阈值。
- 本小节不依赖旧版 Section 02 的位长文档；旧结果按新的依赖层次迁入。

## 文献综述

线性代数与行列式界参考 Horn–Johnson [1]；分数无关消元的标准来源为 Bareiss [2]；有理矩阵行列式、逆矩阵、线性方程组和有理高斯消元的多项式位复杂度见 Schrijver [3] 第 3 章（§3.2 Theorem 3.2、§3.3 Theorem 3.3）；矩阵规范形、精确矩阵算法及中间表达式增长的控制可参考 Storjohann [4]；二进制编码与输入长度约定见 Garey 和 Johnson [5]；整数、有理数和多项式的标准位复杂度背景见 von zur Gathen 和 Gerhard [6]。

这些来源的分工是：Horn–Johnson 支持 Hadamard 行列式界和伴随矩阵公式；Bareiss 支持整数保持消元与子式界；Schrijver 与 Storjohann 支持有理线性代数算法及多项式位复杂度的整体论证；Garey–Johnson 与 von zur Gathen–Gerhard 固定输入编码和位操作模型。02.05.01 的逐工具表格在具体引用处分别指向这些来源，不用一个笼统的多项式界代替具体的参数依赖。

## 参考文献

> 采用 GB/T 7714 格式，按本 Subsection 文献综述首次出现顺序列出。

[1] HORN R A, JOHNSON C R. Matrix Analysis[M]. 2nd ed. Cambridge: Cambridge University Press, 2013.

[2] BAREISS E H. Sylvester's identity and multistep integer-preserving Gaussian elimination[J]. Mathematics of Computation, 1968, 22(103): 565-578. DOI:10.1090/S0025-5718-1968-0226829-0.

[3] SCHRIJVER A. Theory of Linear and Integer Programming[M]. Chichester: John Wiley & Sons, 1986. ISBN 978-0-471-90854-8.

[4] STORJOHANN A. Algorithms for Matrix Canonical Forms[D]. Zurich: ETH Zurich, 2000. URL: https://www.research-collection.ethz.ch/bitstream/handle/20.500.11850/145127/1/eth-24018-01.pdf.

[5] GAREY M R, JOHNSON D S. Computers and intractability: a guide to the theory of NP-completeness[M]. San Francisco: W. H. Freeman, 1979.

[6] VON ZUR GATHEN J, GERHARD J. Modern computer algebra[M]. 3rd ed. Cambridge: Cambridge University Press, 2013.
