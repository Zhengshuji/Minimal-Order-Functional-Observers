# 03.01 通用数学工具

本小节是 Section 03 的代数工具层：先整理矩阵束的正规秩、最小秩与最大子式，再依次给出 Bézout/窗口、Gram 证书、子式 Gram 核与 Cauchy–Binet 压缩、精确半代数采样与共享表示接口，以及整数核基/零化子的显式位长界和实代数判定工具。

| Result | 内容 |
|---|---|
| 03.01.01 | 矩阵束正规秩、最小秩与最大子式 gcd |
| 03.01.02 | Bézout 判据、次数窗口矩阵与线性方程 |
| 03.01.03 | 线性系统可解性与 Gram 证书 |
| 03.01.04 | Cauchy–Binet 压缩 |
| 03.01.05 | 精确半代数采样与自由行提升 |
| 03.01.06 | 整数核基与零化子的显式位长界 |
| 03.01.07 | 输入派生数据与压缩数据的显式位长界 |
| 03.01.08 | 实代数判定与网格插值 |

## 内部调用

- 03.01.01 的矩阵束正规秩与最大子式 gcd 结果是 03.01.03 中 Gram 证书的入口。
- 03.01.02 为 03.01.03 与 03.01.04 提供窗口矩阵与线性方程接口。
- 03.01.04 使用 03.01.02 的窗口矩阵，并把 $K_M$ 的压缩结果用于 $P=QB$ 与联合压缩 $P=(\lambda\hat X-\hat G)TB_S$。
- 03.01.05 只提供精确半代数采样、共享实一元表示及其自由行提升接口；有理内逆与一般行空间提升引用 02.05.01、00.02.02 与 02.01.01。
- 03.01.06 为 03.01.07 与 03.02.03 提供整数核基、整数零化子的位长界；03.01.07 提供 $N,D_0,D_{\mathrm{ann}},H_0,H_{A,0}$ 的显式界，替代旧版 02.04.03 的依赖。
- 03.01.08 提供 Renegar 判定与网格插值；03.02.04 与 03.03.05 共用。

## 后续调用

[03.02.02](../03.02_q参数化方法/03.02.02_基于秩分解的构造与XP复杂度.md)、[03.03.03](../03.03_ell参数化方法/03.03.03_基于Grassmann坐标卡的构造与FPT复杂度.md) 与 [03.04.02](../03.04_一般复杂度方法/03.04.02_存在实数公式的见证提取与统一构造复杂度.md) 调用 03.01.05 的采样假设与共享表示；03.03.05 的 FPT 复杂度使用 03.01.04 的 Gram 核。

## 外部文献

- 压缩矩阵束谱条件的 gcd 判据见 Fernando, [arXiv:2609.33615v1](https://arxiv.org/abs/2609.33615)。
- 精确半代数采样见 S. Basu, R. Pollack, M.-F. Roy, “On computing a set of points meeting every cell defined by a family of polynomials on a variety”, *J. Complexity* 13 (1997), 28–37；并见同作者 *Algorithms in Real Algebraic Geometry*, 2nd ed., Springer, 2006, Algorithm 13.2。
- Renegar 型实代数判定见 J. Renegar, “On the computational complexity and geometry of the first-order theory of the reals”, *Journal of Symbolic Computation* 13 (1992), 255–352。
- 网格插值见 Curticapean, *The simple, little and slow things count*, Theorem 1.38。
- Cauchy–Binet、子式与行列式估计属于标准线性代数，参考 R. A. Horn, C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013。
