# 06.01 几何约化

## 本节成果

- **06.01.01 原始压缩与右块提取。** 可行压缩行空间 $W$ 必落在最大可行空间
  $$
  W_{\max}=\rho(\mathcal O)
  $$
  内，且只由右块组成。由此得到块计数 $b+a_\Sigma=\dim\mathcal O-\kappa\le n$、块重数公式 $m_a=d_{a+2}-d_{a+3}$，以及 $W_0\subseteq W_{\max}$ 的判定。
- **06.01.02 子丛表示与维数公式。** 把 $W_{\max}$ 写成 $\mathbb P^1$ 上的子丛，可行 $W$ 对应核丛 $\mathcal K=\bigoplus_j\mathcal O(e_j)$ 的截面零化子，且
  $$
  \dim W=a_\Sigma+b-\sum_j(e_j+1).
  $$

## 接口

| Result | Lean 模块 | 主要声明 |
|---|---|---|
| 06.01.01 | `lean/Q1/Section06_Kronecker/Subsection01_GeometricReduction/R06_01_01_GeometricReduction/Main.lean` | 右块分解、链分解、块计数相关声明 |
| 06.01.02 | `lean/Q1/Section06_Kronecker/Subsection01_GeometricReduction/R06_01_02_GeometricReduction/Main.lean` | 维数公式与子丛相关声明 |

- 06.01.01 的代数/组合核心已形式化；一般矩阵束到右块直和的几何接口待接。
- 06.01.02 的线性代数部分已形式化；丛映射桥接未形式化。

- Subsection Tools：暂无
- Lean 入口：`lean/Q1/Section06_Kronecker/Subsection01_GeometricReduction/Main.lean`

## 依赖

- **06.01.01**：依赖 00.03.02 的 $W_{\max}$ 与右块结构。
- **06.01.02**：依赖 06.01.01 的右块分解，并引用 Grothendieck 分裂定理与上同调消失。
- **06.01.03**：依赖 06.01.01 与 06.01.02。
