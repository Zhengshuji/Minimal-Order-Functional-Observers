# 05.05 复杂度分析

本小节把 05.02–05.04 的链分解、贪心选择、逐行构造落实为显式位运算算法，并在显式有理输入与有界行槽模型下给出路线末端的 P/FP 结论。标准位复杂度与精确消元参考文献先在本 README 统一列出，Result 文档再引用工具自身的通用位长界。

## 文档

- **[05.05.01 全谱秩检验与贪心选择的位复杂度](05.05.01_全谱秩检验与贪心选择的位复杂度.md)。** 定义全谱秩检验与有限根集秩检验；给出有限根集秩检验的实现路线、有限真子空间有理避让算法、选链的有限异常集构造与位长控制、逐工具逐对象位长表，以及最小投影维数的位复杂度命题。
- **[05.05.02 逐行构造与行槽问题的位复杂度](05.05.02_逐行构造与行槽问题的位复杂度.md)。** 汇总 05.05.01 与 05.04 的代价，给出固定行数行槽问题的判定、最小行数计算与构造结论，证明有理输入下 $\mathbb Q/\mathbb R/\mathbb C$ 三个基域的最小可行行数相同，并给出 $\operatorname{rank}L_0=r_0$ 时的 $\mathrm{OPT}^{\mathrm{slot}}/\mathrm{FIND}_{\min}^{\mathrm{slot}}/\mathrm{MINFIND}^{\mathrm{slot}}$ 的 FP 结论。

## 定义表

> 本表登记本小节引用的定义性对象；定义正文见 05.05.01 的 §3。

| 记号 / 名称 | 类别 | 含义 | 定义处 | 适用范围 |
|---|---|---|---|---|
| 全谱秩检验 | 判定问题 | $\operatorname{rank}M(\alpha)\ge s$ 对所有 $\alpha\in\mathbb C$ 成立 | [05.05.01.1](05.05.01_全谱秩检验与贪心选择的位复杂度.md) | 有理仿射矩阵束 |
| 有限根集上的秩检验 | 判定问题 | 只在给定非零多项式根集上检验秩 | [05.05.01.1](05.05.01_全谱秩检验与贪心选择的位复杂度.md) | 有理仿射矩阵束 |
| 基域变体最小可行行数 | 数值量 | $q_{\min}^{\mathbb F}$，$\mathbb F\in\{\mathbb Q,\mathbb R,\mathbb C\}$ | [05.05.02.2](05.05.02_逐行构造与行槽问题的位复杂度.md) | 有理输入、行槽模型 |

## 文献综述

本小节的位复杂度分析使用标准精确位运算模型与有理线性代数、单变量多项式算法的经典位长界：Bareiss 消元与 Hadamard 界（Horn–Johnson [1]、Bareiss [2]）；线性规划与整数规划中的有理线性代数位长界（Schrijver [3]）；矩阵标准形的算法与位复杂度（Storjohann [4]）；判定、优化与搜索问题类 P/FP 的标准区分（Garey–Johnson [5]）；精确整数运算、多项式 gcd 与插值的标准位复杂度分析（von zur Gathen–Gerhard [6]）。子结式 gcd 与全谱秩检验的具体实现由 05.05.01 给出，通用有理线性代数工具及其位长界引用 02.05.01–02.05.04，不在此重复。

## 参考文献

> 采用 GB/T 7714 格式，按文献综述中首次出现顺序列出。

[1] HORN R A, JOHNSON C R. Matrix Analysis[M]. 2nd ed. Cambridge: Cambridge University Press, 2013.

[2] BAREISS E H. Sylvester's identity and multistep integer-preserving Gaussian elimination[J]. Mathematics of Computation, 1968, 22(103): 565-578. DOI:10.1090/S0025-5718-1968-0226829-0.

[3] SCHRIJVER A. Theory of Linear and Integer Programming[M]. Chichester: John Wiley & Sons, 1986. ISBN 978-0-471-90854-8.

[4] STORJOHANN A. Algorithms for Matrix Canonical Forms[D]. Zurich: ETH Zurich, 2000. URL: https://www.research-collection.ethz.ch/bitstream/handle/20.500.11850/145127/1/eth-24018-01.pdf.

[5] GAREY M R, JOHNSON D S. Computers and intractability: a guide to the theory of NP-completeness[M]. San Francisco: W. H. Freeman, 1979.

[6] VON ZUR GATHEN J, GERHARD J. Modern computer algebra[M]. 3rd ed. Cambridge: Cambridge University Press, 2013.
