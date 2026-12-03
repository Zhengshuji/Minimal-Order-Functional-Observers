# 成果依赖与覆盖审计（自动生成）

> 由 `scripts/lean/check_dependency_closure.py --render` 生成；数据源 `lean/docs/results.json`。
> `complete` 的成果不得依赖 `partial`/未迁成果；`partial` 必须写明缺口。

| 成果 | 分支 | 状态 | 依赖 | 已形式化的主要声明 | 缺口 |
|---|---|---|---|---|---|
| 00.01.01 | Section00_EquivalentReformulation/Subsection01_Compression | complete | — | `rank_fromRows_eq_rank_add_rank_mul`、`rank_fromRows_add_map`、`finrank_range_prod`、`range_mulVecLin_eq_ker_of_forall`、`pairMap`、`commonKer`、`ker_pairMap` | — |
| 00.01.02 | Section00_EquivalentReformulation/Subsection01_Compression | complete | 00.01.01 | `claim1_rowSpace`、`claim1_rowSpace_compressed`、`claim2_factor`、`claim3_pointwise`、`claim3_pencil_eq`、`claim4_rank_eq`、`compression_criterion`、`SpectralCondition` | — |
| 00.02.01 | Section00_EquivalentReformulation/Subsection02_Subspaces | partial | 00.01.02 | `freePairSpace`、`kappaObs`、`attainable_pairs` | 唯一坐标表示（T ≅ K^{d0}，每个行对的坐标唯一）；矩阵版本主定理（attainable_pairs 的矩阵实例化）；基变换的精确行空间等式（T' = T·diag(Q,Q)） |
| 00.02.02 | Section00_EquivalentReformulation/Subsection02_Subspaces | partial | 00.02.01 | `rowSpace_mul_le`、`sandwich`、`sandwich_converse`、`sandwich_criterion` | 坐标接口（唯一坐标表示）依赖 00.02.01 的补齐 |
| 00.03.01 | Section00_EquivalentReformulation/Subsection03_Projections | partial | 00.01.02 | `pairRowSpace`、`conditions_via_W`、`raw_conditions_via_W` | 实数据、复谱版本（λ∈ℂ 的投影条件）的复化桥接 |
| 00.03.02 | Section00_EquivalentReformulation/Subsection03_Projections | partial | 00.03.01 | `structure_bound`、`projections_eq_and_contained_S` | 实数据/复谱的复化桥接（dim_ℂ Wℂ = dim_ℝ W 与投影相容）；坐标变换到 S 的 Y_S 与位长估计（算法层，未形式化） |
| 02.01.01 | Section02_FeasibilityCertificates/Subsection01_RankConsistency | complete | 00.01.01 | `rank_consistency`、`claim8_disjunction` | — |
| 02.02.01 | Section02_FeasibilityCertificates/Subsection02_SpectralForms | complete | 00.01.02 | `exists_bezout_family_real` | — |
| 02.02.02 | Section02_FeasibilityCertificates/Subsection02_SpectralForms | complete | 02.02.01 | `rowSpace_windowMatrix_eq_windowSet`、`mem_rowSpace_iff_exists_window` | — |
| 02.02.03 | Section02_FeasibilityCertificates/Subsection02_SpectralForms | partial | 02.02.02 | `gramKernelEval_eq_double_sum`、`gramKernelEval_eq_coeff_sum`、`windowGram_eq_compressed` | 推论 16(1) 代价计数；推论 16(3) 复参数形式；结论 17 K_P = det(BBᵀ)K_Q |
| 02.03.01 | Section02_FeasibilityCertificates/Subsection03_Certificates | complete | 00.01.02、02.02.01、02.02.02 | `claim16_i_iff_iii`、`rank_eq_iff_no_common_complex_root`、`pencilMinors_gcd_isConst_iff_no_common_complex_root`、`claim16_iii_implies_iv`、`claim16_ii_implies_iv`、`claim16_iv_iff_v`、`claim16_iv_implies_i` | — |
| 02.03.02 | Section02_FeasibilityCertificates/Subsection03_Certificates | complete | 02.02.01、02.02.02、02.03.01 | `gram_certificate`、`claim11_iff_gram` | — |
| 02.03.03 | Section02_FeasibilityCertificates/Subsection03_Certificates | complete | 02.03.01、02.03.02 | `prop4_r0_iff_spectral`、`decR0_correct` | — |
| 02.04.01 | Section02_FeasibilityCertificates/Subsection04_RationalData | complete | — | `exists_rational_bases_bounded`、`bitLenMat_le_inputLen`、`claim12_iff_gram` | — |
| 03.01.01 | Section03_ParametricComplexity/Subsection01_SizeBounds | partial | 02.02.03、02.03.01、02.04.01 | `gramEntry_bitLen_le_of_rows`、`gramEntry_bitLen_le_of_rows_log` | 结论 20(1)(2)(3)(4) 未形式化；附录 A（结论 28–34）未形式化 |
| 03.02.01 | Section03_ParametricComplexity/Subsection02_FixedOrder | partial | 02.04.01、02.03.02、03.01.01 | `chart_count_le`、`chart_count_le_pow`、`beta_le_L_pow` | 02.04.01 的有理 chart 数据实例化；定理 1 的整体复杂度界（依赖 03.01.01 的 β 与 02.04.01 的 chart 数据）；pivot chart 数据（PivotChartData） |
| 04.01.01 | Section04_MinimalOrder/Subsection01_MinimalOrderTheorem | partial | 00.01.02 | `DEC`、`DEC_succ`、`fromRows_zero_mul`、`fromRows_zero_pencil`、`rowSpace_fromRows_zero`、`rank_fromRows_zero`、`rowSpace_mul_congr`、`rowSpace_pencil_congr`、`rawAlgebraic_iff_rowSpace`、`rawSpectral_iff_finrank`、`rawConditions_congr` | 饱和性（Claim 4）；MINDEC 退化（Claim 5）；最小阶公式与上界（Claim 6） |
| 05.01.01 | Section05_FibreGeometry/Subsection01_FibreStructure | partial | — | `fibre_nonempty_iff`、`fibre_eq_coset`、`fibre_prod_nonempty_iff`、`fibre_prod_coset` | 结论 43（行对与可达集）未形式化；维数 q·a 与 F_U≅∏(U∩T) 未形式化 |
| 05.01.02 | Section05_FibreGeometry/Subsection01_FibreStructure | partial | 05.01.01 | `le_rank_map_of_isUnit_gcd_minor`、`rank_lt_of_gcd_pos`、`specialized_common_factor` | 结论 45 的纤维实例化（∃ G'∈F_U）未迁；结论 47（内蕴形式）未形式化；结论 48（有理见证）未形式化 |
| 05.03.01 | Section05_FibreGeometry/Subsection03_FixedRows | partial | 05.01.01 | `fixedRowFibre_nonempty_iff`、`fixedRowFibre_eq_coset`、`finrank_fixedRowDir` | 固定行模型（H_0/G_0/W_0）的实例化 |
| 06.02.01 | Section06_Kronecker/Subsection02_Combinatorics | partial | 06.01.02 | `tight_union`、`tight_inter`、`hall_sup_of_tight` | 03.01.02 子丛表示与维数公式（未迁）；Rado 型完整选列判据（PinnedRado 未迁） |
| 06.02.02 | Section06_Kronecker/Subsection02_Combinatorics | partial | 06.02.01 | `hall_iff_prefix`、`hall_iff_prefix_columns`、`sup_eq_min` | 结论 68 的 c(e_j)/g(e_j)/D_det 计数形式；PinnedDP / PinnedMaxLast（DP 与最大末项压缩）未迁 |
| 06.03.01 | Section06_Kronecker/Subsection03_RowSlotComplexity | partial | 06.01.02、06.02.03 | `exists_map_eq_finrank_of_le`、`finrank_comap_eq`、`union_sup` | 03.01.02 子丛表示（未迁）；03.02.03 动态规划（未迁）；行槽模型最小阶公式 |
