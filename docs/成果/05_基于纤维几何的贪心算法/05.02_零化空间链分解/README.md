# 05.02 零化空间链分解

本小节把 05.01.02 的空间谱条件转到环境空间 $\mathcal R$ 的对偶空间中，用向量链族表示候选空间 $U$，并把最小投影维数写成链长总和的最大化问题。该分解是 05.03 贪心算法和 05.05 位复杂度分析的直接输入。

## 文档

- **[05.02.01 空间谱条件的零化空间链分解](05.02.01_空间谱条件的零化空间链分解.md)。** 定义环境空间 $\mathcal R$、对偶算子 $\mathcal A$、方向空间的对偶 $\mathcal K$、允许首向量空间 $\mathfrak B_d$ 与两项独立性检验；给出入口检验 $Q_0\subseteq\mathcal R$（并与 $W_0\subseteq W_{\max}$ 建立等价接口）、对偶条件、链基和 $\omega_*$ 的链表示。

## 定义表

> 本表登记本小节引用的定义性对象；定义正文见 05.02.01 的 §3。

| 记号 / 名称 | 类别 | 含义 | 定义处 | 适用范围 |
|---|---|---|---|---|
| $\mathcal R$、$\mu$ | 环境空间 | $\sum_{i=0}^{k-1}T_{\ker}Z_S^i$ 及其维数 | [05.02.01.1](05.02.01_空间谱条件的零化空间链分解.md) | Section 05 |
| $\mathcal X$、$\mathcal A$ | 对偶空间与算子 | $\mathcal X=\mathcal R^\vee$，$(\mathcal A x)(h)=x(hZ_S)$ | [05.02.01.1](05.02.01_空间谱条件的零化空间链分解.md) | Section 05 |
| $\mathcal K$ | 对偶方向空间 | $\{x\in\mathcal X:x(T_{\ker})=0\}$ | [05.02.01.1](05.02.01_空间谱条件的零化空间链分解.md) | Section 05 |
| $\Lambda$、$\Gamma_\alpha$ | 对偶子空间 | $\Lambda=U^\perp$，$\Gamma_\alpha=(\alpha I-\mathcal A)\mathcal K$ | [05.02.01.4](05.02.01_空间谱条件的零化空间链分解.md) | Section 05 |
| $\mathfrak B_d$ | 允许链首空间 | $\{v\in\mathcal X:\mathcal A^iv\in Q_0^\perp\ (i<d),\ \mathcal A^iv\in\mathcal K\ (i<d-1)\}$ | [05.02.01.4](05.02.01_空间谱条件的零化空间链分解.md) | Section 05 |
| 两项独立性检验 | 条件 | 全有限谱点检验与链尾检验 | [05.02.01.5](05.02.01_空间谱条件的零化空间链分解.md) | Section 05 |

## 文献综述

本小节的工具是有限维向量空间的对偶、湮灭子、线性无关性与 Cayley–Hamilton 定理，均属标准线性代数。相关标准参考见 Horn–Johnson [1]；环境空间与链分解的具体陈述、证明由本条给出。

## 参考文献

> 采用 GB/T 7714 格式。

[1] HORN R A, JOHNSON C R. Matrix Analysis[M]. 2nd ed. Cambridge: Cambridge University Press, 2013.
