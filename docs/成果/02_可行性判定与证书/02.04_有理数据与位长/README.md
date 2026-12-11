# 02.04 有理数据与位长

## 本节成果

- **02.04.01 整数补基与坐标变换位长。** 把 $S$ 的有理基按增秩扫描补成 $\mathbb Q^m$ 的基，给出清分母因子 $D$、整数补基 $T=DB$、坐标变换 $Y_T=T^{-1}$ 的元素位长界，以及扫描的查询数。

- **02.04.02 有理基与零化子的位长界。**
  - Claim 1：对 $M\in\mathbb Q^{m\times n}$，$\ker M$ 的基 $N$、$\operatorname{row}M$ 的基 $R_{\mathrm{row}}$、以及满足 $\ker D=\operatorname{row}M$ 的 $D$，都可在 $\operatorname{poly}(m,n,\tau_0)$ 位操作内算出，元素位长 $\le\tau_M$。
  - Proposition 2：$N$、$\mathcal T_{\mathrm{pair}}$、$S$、$\mathcal V_{\mathrm{cand}}$、$W_0$ 的有理基，以及补基矩阵 $E_Q$，都可在 $\operatorname{poly}(\mathcal L)$ 位操作内算出，元素位长为 $\operatorname{poly}(\mathcal L)$。

- **02.04.03 输入派生数据与压缩数据的位长界。** 构造整数核基、压缩行对矩阵的零化子及规定行压缩数据，给出共同分母和显式位长界。
- **02.04.04 Chart 数据基的位长与构造。** 构造 $\mathcal T_{\mathrm{pair}},S,\mathcal V_{\mathrm{cand}},W_0$ 的有理基及补基 $E_Q$，给出 $\operatorname{poly}(\mathcal L)$ 位操作的显式构造。

## 接口

| Result | Lean 模块 | 主要声明 |
|---|---|---|
| 02.04.01 | `lean/Q1/Section02_FeasibilityCertificates/Subsection04_RationalData/R02_04_01_IntegerCompletion/Main.lean` | `exists_bounded_coordinate_change`、`bounded_change_from_ordered_completion`、`scanCoordinateRows_queries`、`scanCoordinateRows_two_batches_queries`、`scanCoordinateRows_span` |
| 02.04.02 | `lean/Q1/Section02_FeasibilityCertificates/Subsection04_RationalData/R02_04_02_RationalBasis/Main.lean` | `exists_rational_bases_bounded`、`exists_row_basis_bounded`、`exists_kernel_basis_bounded`、`exists_annihilator_bounded`、`exists_chart_data_bounded`、`exists_completion_bounded`、`rowSpace_ssMat` |
| 02.04.03 | `lean/Q1/Section02_FeasibilityCertificates/Subsection04_RationalData/R02_04_03_InputCompressionBounds/Main.lean` | `compressedPairMatrix_bitLen_le`、`input_compressedPair_annihilator_bound` |
| 02.04.04 | `lean/Q1/Section02_FeasibilityCertificates/Subsection04_RationalData/R02_04_04_ChartDataBases/Main.lean` | `exists_chart_data_bounded`、`rowSpace_ssMat`、`exists_completion_bounded`（转出自 02.04.02） |

- 02.04.03 部分形式化。整数核基的显式小界与指定共同分母见纸面证明。
- 02.04.04 的入口为 `R02_04_04_ChartDataBases`，声明转出自 02.04.02 的 `R02_04_02_RationalBasis`（见其 §3.2）。
- 02.04.01 的选行、换基与单步位界已形式化；$k$ 步消元复合的总位界未形式化（见 3.2 与 4.2）。
- 02.04.02 部分形式化：Claim 2 与 Proposition 2 已形式化；Claim 1、Claim 3、Corollary 1 见纸面证明。
- 模块构建通过，未见 `sorry`/`admit`。

- Subsection Tools：暂无
- Lean 入口：`lean/Q1/Section02_FeasibilityCertificates/Subsection04_RationalData/Main.lean`

## 依赖

- **02.04.01**：依赖 00.03.02 的 $B^{-1}$ 代数规格；使用有理线性代数与 Hadamard 不等式。
- **02.04.02**：依赖 02.04.01 的整数补基与坐标变换；只使用有理线性代数与全局定义中的 $\mathcal T_{\mathrm{pair}},S,\mathcal V_{\mathrm{cand}}$。
- **后继**：02.04.03 用 02.04.02 的整数核基构造与零化子恒等式；02.04.04 用 02.04.01 的增秩选行与 02.04.02、02.04.03 的数据位长；03.03.01 用 $\mathcal V_{\mathrm{cand}}$ 与 $E_Q$ 作为 chart 的坐标来源。
- 02.04.01 承接 00 分支的投影结构；其余三条只处理有理数据的位长与构造。
