# 04.01 Kronecker 分解

本小节从矩阵束的 Kronecker 标准形出发，把最大可行空间的矩阵束约化为右块直和，并给出有理右块指标、块计数与块重数。公共的 $W_{\max}=\rho(\mathcal O)$ 及其最大性使用 Section 02 的结论，不在本小节重新证明。

## 文档

- **[04.01.01 Kronecker 分解与右块提取](04.01.01_Kronecker分解与右块提取.md)。** 证明可行 $W$ 只含右块，给出右块投影、右块定位、块计数与块重数。
- **[04.01.02 有理右块提取](04.01.02_有理右块提取.md)。** 从显式有理输入构造右块指标、右块数 $b$ 与阶次和 $a_\Sigma$，并给出输出位长与位复杂度。

## 文献综述

04.01.01 使用两个外部标准结果：一般矩阵束的 Kronecker 标准形，以及 Kalman 可观测链分解。前者的块分类与秩性质见 Beelen–Van Dooren [1] 和 Gantmacher [2]，后者的链长公式见 Kailath [3] 第 6 章。这些外部结果集中写在 04.01.01 的 §2.3；04.01.01 的 Lemma 是结合这些外部结果得到的项目内结论，不是外部原文条目的复述。

## 参考文献

> 采用 GB/T 7714 格式，按本 Subsection 文献综述首次出现顺序列出。

[1] BEELEN T G J, VAN DOOREN P. An improved algorithm for the computation of Kronecker's canonical form of a singular pencil[J]. Linear Algebra and its Applications, 1988, 105: 9–65. DOI:10.1016/0024-3795(88)90003-1.

[2] GANTMACHER F R. The Theory of Matrices: Vol. II[M]. New York: Chelsea Publishing Company, 1959.

[3] KAILATH T. Linear Systems[M]. Englewood Cliffs, NJ: Prentice-Hall, 1980.
