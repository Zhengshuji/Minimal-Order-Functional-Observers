# 00.03 投影与结构界

## 本节成果

- **00.03.01 条件的行空间形式。** 把 $(5a)$、$(5b)$ 翻译成 $W=\operatorname{row}[H\ H_A]$ 上的投影条件：
  $$
  (5a)\iff\pi_2(W)\subseteq\pi_1(W),\qquad
  (5b)\iff\dim_{\mathbb C}\pi_\lambda(W_{\mathbb C})=\dim_{\mathbb C}\pi_1(W_{\mathbb C})\quad(\forall\lambda\in\mathbb C);
  $$
  并给出推论：条件成立时 $\pi_2(W)=\pi_1(W)$（Corollary 1）。
- **00.03.02 结构界与投影落在 $S$。** 可行 $W$ 满足
  $$
  \omega+1\le\dim W\le2\omega,\qquad
  \pi_1(W)=\pi_2(W)\subseteq S=\operatorname{row}(AN),
  $$
  其中 $\omega=\dim\pi_1(W)$ 且 $\omega>0$；并给出坐标变换 $B^{-1}$ 使 $S$ 落到前 $\ell=\dim S$ 个坐标。
- **00.03.03 整数补基与坐标变换位长。** 把 $S$ 的有理基补成 $\mathbb Q^m$ 的一组基，给出清分母因子 $D$、整数补基 $T=DB$ 与清分母后的坐标变换 $Y_T=T^{-1}$ 的元素位长界，以及扫描构造的查询数 $r+m$。

## 接口

| Result | Lean 模块 | 主要声明 |
|---|---|---|
| 00.03.01 | `lean/Q1/Section00_EquivalentReformulation/Subsection03_Projections/R00_03_01_RowSpaceForm/Main.lean` | `pi1`、`pi2`、`piLam`、`pairRowSpace`、`pi1_pairRowSpace`、`pi2_pairRowSpace`、`piLam_pairRowSpace`、`conditions_via_W`、`conditions_via_W_complex_of_real`、`raw_conditions_via_W`、`pi1_eq_pi2_of_spectral` |
| 00.03.02 | `lean/Q1/Section00_EquivalentReformulation/Subsection03_Projections/R00_03_02_StructureBound/Main.lean` | `pi1_eq_pi2_of_spectral`、`finrank_le_two_mul_of_pi1_eq_pi2`、`finrank_add_one_le_of_spectral`、`projections_eq_and_contained_S`、`structure_bound`、`real_structure_bound` |
| 00.03.03 | `lean/Q1/Section00_EquivalentReformulation/Subsection03_Projections/R00_03_03_IntegerCompletion/Main.lean` | `exists_bounded_coordinate_change`、`bounded_change_from_ordered_completion`、`integer_completion_coordinate_change`、`scanCoordinateRows_queries`、`scanCoordinateRows_two_batches_queries`、`scanCoordinateRows_span` |

- 00.03.01、00.03.02 已完整形式化；00.03.03 只缺 $k$ 步消元复合的多项式位界，其余声明已形式化。
- 三个模块均已构建通过，未见 `sorry`/`admit`。

- Subsection Tools：暂无
- Lean 入口：`lean/Q1/Section00_EquivalentReformulation/Subsection03_Projections/Main.lean`

## 依赖

- **00.03.01**：依赖 00.01.02 的 $(5a)/(5b)$ 压缩形式，以及 00.02.02 的 $W=\operatorname{row}[H\ H_A]$；Corollary 1 的声明在 `R00_03_01_RowSpaceForm/Corollary.lean`。
- **00.03.02**：依赖 00.03.01 的投影形式、可行性与 Corollary 1。
- **00.03.03**：依赖 00.03.02 的 $B^{-1}$ 代数规格，并使用 02.04.01 的有理基输入位长接口。
- 本节不依赖 00.04 及之后的 Result；后续 04.02.01 用 00.03.02 的界给出谱下界。
- 全局输入为原问题数据 $A,C,L_0$ 与自由行块 $R$；全局记号以 `docs/全局定义表.md` 为准。
