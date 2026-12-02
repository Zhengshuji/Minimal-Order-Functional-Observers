# 成果依赖与覆盖审计（自动生成）

> 由 `scripts/lean/check_dependency_closure.py --render` 生成；数据源 `docs/Lean/results.json`。
> `complete` 的成果不得依赖 `partial`/未迁成果；`partial` 必须写明缺口。

| 成果 | 分支 | 状态 | 依赖 | 已形式化的主要声明 | 缺口 |
|---|---|---|---|---|---|
| 00.01.01 | Foundations | complete | — | `rank_fromRows_eq_rank_add_rank_mul`、`rank_fromRows_add_map`、`finrank_range_prod`、`range_mulVecLin_eq_ker_of_forall`、`pairMap`、`commonKer`、`ker_pairMap` | — |
| 00.01.02 | Foundations | complete | 00.01.01 | `compression_criterion`、`rawAlgebraic_iff_compressed`、`rawAlgebraic_iff_rowSpace_raw`、`compressedAlgebraic_iff_rowSpace`、`rawSpectral_iff_compressed`、`exists_factor_of_rawAlgebraic`、`rank_HA_eq_rank_H_of_rawSpectral` | — |
| 01.01.01 | Foundations | complete | 00.01.02 | `DEC`、`DEC_succ`、`rawConditions_congr`、`rawAlgebraic_iff_rowSpace`、`rawSpectral_iff_finrank` | — |
| 00.02.01 | Foundations | complete | 00.01.02 | `pairMap`、`freePairSpace`、`kappaObs`、`attainable_pairs` | — |
| 00.02.02 | Foundations | complete | 00.02.01 | `rowSpace_mul_le`、`sandwich`、`sandwich_converse` | — |
| 00.03.01 | Foundations | complete | 00.01.02 | `pairRowSpace`、`conditions_via_W` | — |
| 00.03.02 | Foundations | partial | 00.03.01 | `structure_bound`、`projections_eq_and_contained_S` | 附注（坐标变换）部分未迁 |
| 02.01.01 | DEC | complete | 00.01.01 | `rank_consistency`、`claim8_disjunction` | — |
| 02.02.01 | DEC | complete | 00.01.02 | `exists_bezout_family_real` | — |
| 02.04.01 | DEC | complete | — | `exists_rational_bases_bounded`、`bitLenMat_le_inputLen`、`claim12_iff_gram` | — |
| 02.02.02 | DEC | complete | 02.02.01 | `rowSpace_windowMatrix_eq_windowSet`、`mem_rowSpace_iff_exists_window` | — |
| 02.03.01 | DEC | complete | 00.01.02、02.02.01、02.02.02 | `claim16_i_iff_iii`、`claim16_iii_implies_iv`、`claim16_iv_iff_v`、`spectral_iff_minors` | — |
| 02.03.02 | DEC | complete | 02.02.01、02.02.02、02.03.01 | `gram_certificate`、`claim11_iff_gram` | — |
| 02.03.03 | DEC | complete | 02.03.01、02.03.02 | `prop4_r0_iff_spectral`、`decR0_correct` | — |
| 02.02.03 | DEC | partial | 02.02.02 | `gramKernelEval_eq_double_sum`、`gramKernelEval_eq_coeff_sum`、`windowGram_eq_compressed` | 推论 16(1) 代价计数；推论 16(3) 复参数形式；结论 17 K_P = det(BBᵀ)K_Q |
| 03.01.01 | DEC | partial | 02.04.01 | `gramEntry_bitLen_le_of_rows`、`gramEntry_bitLen_le_of_rows_log` | 结论 20(1) 输入派生有理数据的位长；结论 20(2) X,G 的次数与单项式计数；结论 20(4) β ≤ 240 q n^5 L |
| 03.02.01 | DEC | partial | 02.04.02、02.03.02、03.01.01 | `chart_count_le`、`chart_count_le_pow`、`beta_le_L_pow` | 02.04.02 的有理 chart 数据实例化；定理 1 的整体复杂度界（依赖 03.01.01 的 β 与 02.04.02 的 chart 数据）；pivot chart 数据（PivotChartData） |
| 05.01.01 | FibreGeometry | complete | — | `fibre_nonempty_iff`、`fibre_eq_coset`、`fibre_prod_nonempty_iff`、`fibre_prod_coset` | — |
| 05.01.02 | FibreGeometry | partial | 05.01.01 | `le_rank_map_of_isUnit_gcd_minor`、`rank_lt_of_gcd_pos`、`specialized_common_factor` | 结论 45 的纤维实例化（∃ G' ∈ F_U、F = ℂ(y) 与纤维参数化对接） |
| 05.03.01 | FibreGeometry | partial | 05.01.01 | `fixedRowFibre_nonempty_iff`、`fixedRowFibre_eq_coset`、`finrank_fixedRowDir` | 固定行模型（H_0/G_0/W_0）的实例化 |
| 06.02.01 | Kronecker | partial | 06.01.02 | `tight_union`、`tight_inter`、`hall_sup_of_tight` | 06.01.02 子丛表示与维数公式（未迁）；Rado 型完整选列判据（PinnedRado 未迁） |
| 06.02.02 | Kronecker | partial | 06.02.01 | `hall_iff_prefix`、`hall_iff_prefix_columns`、`sup_eq_min` | 结论 68 的 c(e_j)/g(e_j)/D_det 计数形式；PinnedDP / PinnedMaxLast（DP 与最大末项压缩）未迁 |
| 06.03.01 | Kronecker | partial | 06.01.02、06.02.03 | `exists_map_eq_finrank_of_le`、`finrank_comap_eq`、`union_sup` | 06.01.02 子丛表示（未迁）；06.02.03 动态规划（未迁）；行槽模型最小阶公式 |
