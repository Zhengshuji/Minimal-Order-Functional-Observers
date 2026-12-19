# 02.02 矩阵路径的两种压缩

02.01 已经完成矩阵路径 $L\to(H,H_A)$。本小节在 $(H,H_A)$ 上继续作两种压缩：一种把矩阵束压到全列秩的 $Q(\lambda)=\lambda X-G$，另一种把目标行空间坐标化到 $S$ 并写成坐标矩阵。本条目不处理投影路径；投影、$U$ 与后续商空间分析分别放在 02.01 和 02.03。

## 文档

- **[02.02.01 全列秩矩阵束压缩](02.02.01_全列秩矩阵束压缩.md)。** 用秩分解 $H=XB_H$ 得到 $Q(\lambda)=\lambda X-G$，把压缩判据改写到全列秩矩阵束上；由 $(X,G)$ 恢复 $(H,H_A)$，并由 $(X,G,B_H)$ 恢复自由行块 $R$。
- **[02.02.02 目标空间坐标化压缩](02.02.02_目标空间坐标化压缩.md)。** 引入 $S=\operatorname{row}(AN)$，证明可行压缩对的两块行都落在 $S$ 中，取 $S$ 的行基 $B_S$ 写出 $H=\hat HB_S$、$H_A=\hat H_AB_S$ 及其恢复，并给出两种压缩的合并形式 $H=\hat XTB_S$、$H_A=\hat GTB_S$。

## 定义表

| 定义处 | 名称 | 内容 |
|---|---|---|
| [02.02.01.1](02.02.01_全列秩矩阵束压缩.md) | 秩分解与矩阵束数据 | $H=XB_H$、$G=FX$、$Q(\lambda)$ |
| [02.02.02.1](02.02.02_目标空间坐标化压缩.md) | 目标行空间 | $S=\operatorname{row}(AN)$ 与 $\ell=\dim S$ |

## 依赖

- 内部依赖：`02.02.01` 使用 `02.01.01` 的压缩数据、$M_{\mathrm{pair}}$ 与提升命题；`02.02.02` 使用 `02.01.01` 的压缩数据。
- Section01 依赖：`01.01.01` 的行块与秩条件。

## 文献综述

矩阵束的秩分解、全列秩化和行空间坐标变换属于标准线性代数，可参考 Horn–Johnson [1] 与 Kailath [2]。功能观测器文献中的压缩矩阵束与秩条件见 Darouach [3]、Fernando、Trinh 和 Jennings [4]、Darouach 和 Fernando [5]，以及 Fernando 的两篇预印本 [6,7]。本条不把这些文献的具体构造作为前提；它把 $(H,H_A)$ 上的两种压缩并列整理：一是全列秩矩阵束 $Q$，二是目标空间 $S=\operatorname{row}(AN)$ 的坐标化。后一种坐标化直接在 $(H,H_A)$ 上进行，不经过 $X,G$。

## 参考文献

> 采用 GB/T 7714 格式，按本 Subsection 文献综述首次出现顺序列出。

[1] HORN R A, JOHNSON C R. Matrix Analysis[M]. 2nd ed. Cambridge: Cambridge University Press, 2013.

[2] KAILATH T. Linear systems[M]. Englewood Cliffs, NJ: Prentice-Hall, 1980.

[3] DAROUACH M. Existence and design of functional observers for linear systems[J]. IEEE Transactions on Automatic Control, 2000, 45(5): 940-943. DOI:10.1109/9.855556.

[4] FERNANDO T L, TRINH H M, JENNINGS L S. Functional observability and the design of minimum order linear functional observers[J]. IEEE Transactions on Automatic Control, 2010, 55(5): 1268-1273. DOI:10.1109/TAC.2010.2042761.

[5] DAROUACH M, FERNANDO T L. On the existence and design of functional observers[J]. IEEE Transactions on Automatic Control, 2020, 65(6): 2751-2759. DOI:10.1109/TAC.2019.2944904.

[6] FERNANDO T. A minimum-order functional observer beyond the Darouach and Luenberger constructions[EB/OL]. (2026-09-27)[2026-12-17]. https://arxiv.org/abs/2609.33615v1.

[7] FERNANDO T. Complete characterization of minimum-order functional observers from Darouach to Luenberger[EB/OL]. (2026-11-30)[2026-12-17]. https://arxiv.org/abs/2609.37992v2.
