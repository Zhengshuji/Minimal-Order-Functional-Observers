# 02.01 原问题的等价变形

本小节完成原问题的两条完整等价路径：矩阵路径把两条秩条件写成压缩数据 $(H,H_A)$ 上的条件；子空间路径把同一组条件写成行对空间 $W=\operatorname{row}[H\ H_A]$ 上的投影条件，并引入关键变量 $U=\pi_1(W)$。两条路径在本小节各自闭合，后续 02.02、02.03 只是分别对它们作进一步分析。

## 文档

- **[02.01.01 压缩判据（含秩恒等式）](02.01.01_压缩判据（含秩恒等式）.md)。** 以 Lemma 给出通用秩恒等式；分别定义核空间与压缩数据，证明 $(5a)$ 的行空间形式、$(5b)$ 的逐点秩形式、因子化与秩相等；定义 $M_{\mathrm{pair}}$，以 Proposition 给出由 $(H,H_A)$ 到 $R$ 的内逆提升，并以 Remark 给出该提升的非唯一性。
- **[02.01.02 子空间表示与投影条件](02.01.02_子空间表示与投影条件.md)。** 定义 $\mathcal T_{\mathrm{pair}}$、$W$、$\rho$、$\pi_1,\pi_2,\pi_\lambda$ 与 $U$，证明 $(5a)(5b)$ 的投影形式及关键等式 $U=\pi_1(W)=\pi_2(W)=\pi_\lambda(W)$。

## 定义表

| 定义处 | 名称 | 内容 |
|---|---|---|
| [02.01.01.2](02.01.01_压缩判据（含秩恒等式）.md) | 核空间 | $N$，$\operatorname{col}N=\ker[C;CA]$ |
| [02.01.01.3](02.01.01_压缩判据（含秩恒等式）.md) | 压缩数据 | $H,H_A,\omega,P(\lambda)$ |
| [02.01.01.8](02.01.01_压缩判据（含秩恒等式）.md) | $M_{\mathrm{pair}}$ | $M_{\mathrm{pair}}=[N\ \ AN]$ |
| [02.01.02.1](02.01.02_子空间表示与投影条件.md) | 行对映射 | $\rho(u)=uM_{\mathrm{pair}}$ |
| [02.01.02.2](02.01.02_子空间表示与投影条件.md) | 子空间 | $\mathcal T_{\mathrm{pair}}$ 与 $W$ |
| [02.01.02.3](02.01.02_子空间表示与投影条件.md) | 投影 | $\pi_1,\pi_2,\pi_\lambda,\pi_\infty$ |
| [02.01.02.4](02.01.02_子空间表示与投影条件.md) | $U$ | $U=\pi_1(W)$ |

## 依赖

- 内部依赖：`02.01.02` 使用 `02.01.01` 的 $N$、$H,H_A$、$M_{\mathrm{pair}}$ 与压缩判据。
- Section01 依赖：`01.01.01` 的行块 $L,L_0,R$ 与条件 $(5a)(5b)$。

## 文献综述

线性代数部分参考 Horn–Johnson [1]。功能观测器的固定目标存在性秩条件由 Darouach [2] 建立，Section 01 采用的 $(5a)(5b)$ 即其形式。功能可观测性、存在性以及最小阶/参数化研究见 Fernando、Trinh 和 Jennings [3]、Jennings、Fernando 和 Trinh [4]、Darouach 和 Fernando [5,6]，以及 Fernando 的两篇预印本 [7,8]。这些文献主要直接处理观测器或扩充矩阵的秩条件、谱条件、阶范围与构造；本条不重述这些算法论证，只把作为输入的两条秩条件整理成压缩块 $(H,H_A)$ 与子空间 $W$ 上两套等价的表述。子空间投影、商空间与不变子空间的几何视角可参考 Wonham [9]。

## 参考文献

> 采用 GB/T 7714 格式，按本 Subsection 文献综述首次出现顺序列出。

[1] HORN R A, JOHNSON C R. Matrix Analysis[M]. 2nd ed. Cambridge: Cambridge University Press, 2013.

[2] DAROUACH M. Existence and design of functional observers for linear systems[J]. IEEE Transactions on Automatic Control, 2000, 45(5): 940-943. DOI:10.1109/9.855556.

[3] FERNANDO T L, TRINH H M, JENNINGS L S. Functional observability and the design of minimum order linear functional observers[J]. IEEE Transactions on Automatic Control, 2010, 55(5): 1268-1273. DOI:10.1109/TAC.2010.2042761.

[4] JENNINGS L S, FERNANDO T L, TRINH H M. Existence conditions for functional observability from an eigenspace perspective[J]. IEEE Transactions on Automatic Control, 2011, 56(12): 2957-2961.

[5] DAROUACH M, FERNANDO T L. On the existence and design of functional observers[J]. IEEE Transactions on Automatic Control, 2020, 65(6): 2751-2759. DOI:10.1109/TAC.2019.2944904.

[6] DAROUACH M, FERNANDO T L. Functional detectability and asymptotic functional observer design[J]. IEEE Transactions on Automatic Control, 2023, 68(2): 975-990. DOI:10.1109/TAC.2022.3151732.

[7] FERNANDO T. A minimum-order functional observer beyond the Darouach and Luenberger constructions[EB/OL]. (2026-09-27)[2026-12-17]. https://arxiv.org/abs/2609.33615v1.

[8] FERNANDO T. Complete characterization of minimum-order functional observers from Darouach to Luenberger[EB/OL]. (2026-11-30)[2026-12-17]. https://arxiv.org/abs/2609.37992v2.

[9] WONHAM W M. Linear multivariable control: a geometric approach[M]. 3rd ed. New York: Springer-Verlag, 1985.
