# 06.03 闭右半平面的复杂度下界

[返回章首页](../README.md) · 本节保留第一条下界证明。[06.06](../06.06_闭右半平面的实数存在论完全性/README.md) 用不同的源问题得到更强分类，不依赖本节的频移构造。

禁区固定为 $\Re\lambda\ge0$，设计矩阵取实数。结论是最小秩阈值的 NP-hard 性。困难实例全部可行，且最优值仅有 $n-2,n-1$ 两种可能。纸面证明与精确小例检查已完成，未作 Lean 验证。

## 1. 阅读顺序

1. [06.03.01 从区间次序到无界仿射 Hurwitz 族](06.03.01_从区间次序到无界仿射Hurwitz族.md) 重推三次式、频率分离、盒内外根数与位代价。
2. [06.03.02 单右块相邻两阶的 NP 困难性](06.03.02_单右块相邻两阶的NP困难性.md) 用锚的互素性排除低阶绕行，再构造观测器实例。

## 2. 外部依据与复核边界

- J. Opatrny, [Total Ordering Problem](https://doi.org/10.1137/0208008), SIAM Journal on Computing 8(1), 111–114 (1979)。采用其 NP 完全性结论。
- J. Löfberg, [Static output-feedback stabilization is NP-hard](https://arxiv.org/abs/2609.16886), arXiv:2609.16886 (2026)。三次式与频移合并来自该预印本。06.03.01 重推到 Proposition 4.2 所需的论证，并核算展开系数的位代价。06.03.02 直接接入多项式族，无需假设反馈实现的正确性。

### 2.1 反馈路线的交叉检查

[06.02.06](../06.02_区域Kronecker分解与选列/06.02.06_单右块与静态输出反馈的复杂度归约.md) 保留 SIMO-SOF 的双向接口。核查预印本 §5 时，令 $A_j$ 为基准三次式的超对角伴随矩阵，$b=e_3$ 为末标准列，$\omega=jH$。对实块
$$
\begin{bmatrix}A_j&-\omega I\\ \omega I&A_j\end{bmatrix}
$$
以 $(b,0)$ 输入，两个状态块 $u,v$ 的组合 $u\pm iv$ 分别给出 $((s\mp i\omega)I-A_j)^{-1}b$。故输出行 $(-2h^\top,0)$ 恰给出两个移位分式的负和，其中 $h$ 为参数扰动的升幂系数列。反馈特征行列式中的负号再次抵消，得到 06.03.01 的 $P$。直接块条目的对数位长与展开后多项式系数的多项式位长是不同结论，本文只需后者。

## 3. 回归检查

从仓库根目录运行

~~~powershell
python -m unittest algorithm.test_hurwitz_betweenness algorithm.test_hurwitz_single_block -v
~~~

[归约测试](../../../../algorithm/test_hurwitz_betweenness.py) 用高斯整数构造频移多项式，检查单锚提升、代数下界、行列式恒等式、两组次序约束的枚举赋值和大参数样本。有限样本只用于检查实现；无解实例对全部实参数的排除依赖 06.03.01 §§3–4。
