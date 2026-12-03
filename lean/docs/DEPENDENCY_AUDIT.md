# 成果依赖与覆盖审计（自动生成）

> 由 `scripts/lean/check_dependency_closure.py --render` 生成；数据源 `lean/docs/results.json`。
> `complete` 的成果不得依赖 `partial`/未迁成果；`partial` 必须写明缺口。

| 成果 | 分支 | 状态 | 依赖 | 已形式化的主要声明 | 缺口 |
|---|---|---|---|---|---|
| 00.01.01 | Section00_EquivalentReformulation/Subsection01_Compression | complete | — | `rank_fromRows_eq_rank_add_rank_mul`、`rank_fromRows_add_map`、`finrank_range_prod`、`range_mulVecLin_eq_ker_of_forall`、`pairMap`、`commonKer`、`ker_pairMap` | — |
| 00.01.02 | Section00_EquivalentReformulation/Subsection01_Compression | complete | 00.01.01 | `claim1_rowSpace`、`claim1_rowSpace_compressed`、`claim2_factor`、`claim3_pointwise`、`claim3_pencil_eq`、`claim4_rank_eq`、`compression_criterion`、`SpectralCondition` | — |
| 00.02.01 | Section00_EquivalentReformulation/Subsection02_Subspaces | partial | 00.01.02 | `freePairSpace`、`kappaObs`、`attainable_pairs`、`rowPairMatrix_basis_change` | 唯一坐标表示（T ≅ K^{d0}，每个行对的坐标唯一）；矩阵版本主定理（attainable_pairs 的矩阵实例化） |
| 00.02.02 | Section00_EquivalentReformulation/Subsection02_Subspaces | partial | 00.02.01 | `rowSpace_mul_le`、`sandwich`、`sandwich_converse`、`sandwich_criterion` | 坐标接口（唯一坐标表示）依赖 00.02.01 的补齐 |
| 00.03.01 | Section00_EquivalentReformulation/Subsection03_Projections | partial | 00.01.02 | `pairRowSpace`、`conditions_via_W`、`raw_conditions_via_W` | 实数据、复谱版本（λ∈ℂ 的投影条件）的复化桥接 |
| 00.03.02 | Section00_EquivalentReformulation/Subsection03_Projections | partial | 00.03.01 | `structure_bound`、`projections_eq_and_contained_S` | 实数据/复谱的复化桥接（dim_ℂ Wℂ = dim_ℝ W 与投影相容）；坐标变换到 S 的 Y_S 与位长估计（算法层，未形式化） |
| 02.01.01 | Section02_FeasibilityCertificates/Subsection01_RankConsistency | complete | 00.01.01 | `rank_consistency`、`claim8_disjunction` | — |
| 02.02.01 | Section02_FeasibilityCertificates/Subsection02_SpectralForms | complete | 00.01.02 | `exists_bezout_family_real` | — |
| 02.02.02 | Section02_FeasibilityCertificates/Subsection02_SpectralForms | complete | 02.02.01 | `rowSpace_windowMatrix_eq_windowSet`、`mem_rowSpace_iff_exists_window` | — |
| 02.02.03 | Section02_FeasibilityCertificates/Subsection02_SpectralForms | partial | 02.02.02 | `gramKernelEval_eq_double_sum`、`gramKernelEval_eq_coeff_sum`、`windowGram_eq_compressed`、`card_powersetCard_univ`、`card_powersetCard_le_two_pow` | 推论 16(3) 复参数形式；结论 17 K_P = det(BBᵀ)K_Q |
| 02.03.01 | Section02_FeasibilityCertificates/Subsection03_Certificates | complete | 00.01.02、02.02.01、02.02.02 | `claim16_i_iff_iii`、`rank_eq_iff_no_common_complex_root`、`pencilMinors_gcd_isConst_iff_no_common_complex_root`、`claim16_iii_implies_iv`、`claim16_ii_implies_iv`、`claim16_iv_iff_v`、`claim16_iv_implies_i` | — |
| 02.03.02 | Section02_FeasibilityCertificates/Subsection03_Certificates | complete | 02.02.01、02.02.02、02.03.01 | `gram_certificate`、`claim11_iff_gram` | — |
| 02.03.03 | Section02_FeasibilityCertificates/Subsection03_Certificates | complete | 02.03.01、02.03.02 | `prop4_r0_iff_spectral`、`decR0_correct` | — |
| 02.04.01 | Section02_FeasibilityCertificates/Subsection04_RationalData | complete | — | `exists_rational_bases_bounded`、`bitLenMat_le_inputLen`、`claim12_iff_gram` | — |
| 03.01.01 | Section03_ParametricComplexity/Subsection01_SizeBounds | partial | 02.02.03、02.03.01、02.04.01 | `gramEntry_bitLen_le_of_rows`、`gramEntry_bitLen_le_of_rows_log` | 结论 20(1)(2)(3)(4) 未形式化；附录 A（结论 28–34）未形式化 |
| 03.02.01 | Section03_ParametricComplexity/Subsection02_FixedOrder | partial | 02.04.01、02.03.02、03.01.01 | `chart_count_le`、`chart_count_le_pow`、`beta_le_L_pow` | 02.04.01 的有理 chart 数据实例化；定理 1 的整体复杂度界（依赖 03.01.01 的 β 与 02.04.01 的 chart 数据）；pivot chart 数据（PivotChartData） |
| 03.03.01 | Section03_ParametricComplexity/Subsection03_Parametric | partial | 04.01.01、00.02.02、00.03.02、02.02.03、03.01.01、02.03.03 | `ChartIndex` | 先在补基坐标上枚举枢轴集，逐个构造带单位子阵的图卡。证明任一可行子空间有非零枢轴子式，再将两项秩条件与 Gram 证书接到同一图卡。零自由行与零秩需在枚举前处理，最后对分支数与每支位代价分别计数。 |
| 03.03.02 | Section03_ParametricComplexity/Subsection03_Parametric | partial | 02.03.03、03.02.01、03.03.01 | `threshold_iff_at_cap` | 把 P 实例化为自由行数的 DEC，cap 取原始范围内的 Q−r₀，并单独处理 Q<r₀。将固定阶的图卡多项式编码为存在实数公式，核对编码长度；两条判定时间界需分别给出统一算法及成本。 |
| 04.01.01 | Section04_MinimalOrder/Subsection01_MinimalOrderTheorem | partial | 00.01.02 | `DEC`、`DEC_succ`、`fromRows_zero_mul`、`fromRows_zero_pencil`、`rowSpace_fromRows_zero`、`rank_fromRows_zero`、`rowSpace_mul_congr`、`rowSpace_pencil_congr`、`rawAlgebraic_iff_rowSpace`、`rawSpectral_iff_finrank`、`rawConditions_congr` | 饱和性（Claim 4）；MINDEC 退化（Claim 5）；最小阶公式与上界（Claim 6） |
| 04.02.01 | Section04_MinimalOrder/Subsection02_SpectralBounds | partial | 00.03.01、00.03.02、04.01.01 | `extension_lower_bound` | 从 W 的两投影包含 U₀、V₀ 推出第一条秩界；用非零 W₀ 和复谱条件排除投影与 W 等维，得到严格上界。代入本引理，再通过最小阶定理把 t 换为自由行数。 |
| 04.02.02 | Section04_MinimalOrder/Subsection02_SpectralBounds | partial | 00.03.02、04.02.01 | `graphWithInput` | 取 E 为 U₀+V₀ 的子类型。先证明此集合对加法及标量乘法封闭，并在 b≠0 时计算维数。正向从紧的 W 的一维垂直核选 b 和线性截面；反向用复化后的 PBH 满秩条件验证每个频率，再应用夹逼判据。 |
| 04.03.01 | Section04_MinimalOrder/Subsection03_Construction | partial | 00.02.02、04.01.01 | `bisectStep` | 先判空区间与最大允许阶是否可行。在含首个可行值的闭区间上使用 bisectStep；用 DEC 单调性证明首个可行值仍在新区间，再由 midpoint_bounds 建立区间长度递减。调用计数要证明每次长度至少减半。 |
| 04.03.02 | Section04_MinimalOrder/Subsection03_Construction | partial | 00.02.02、03.03.01、04.03.01 | `liftRows` | 令 I=Fin t、ρ 为乘 [N AN] 的行映射，用图卡行属于行空间构造 hz。此处给出存在性提升；精确算法需选定有理枢轴并解 t 个系统，追踪共享实代数参数的分母、次数与输出位长。 |
| 05.01.01 | Section05_FibreGeometry/Subsection01_FibreStructure | partial | — | `fibre_nonempty_iff`、`fibre_eq_coset`、`fibre_prod_nonempty_iff`、`fibre_prod_coset` | 结论 43（行对与可达集）未形式化；维数 q·a 与 F_U≅∏(U∩T) 未形式化 |
| 05.01.02 | Section05_FibreGeometry/Subsection01_FibreStructure | partial | 05.01.01 | `le_rank_map_of_isUnit_gcd_minor`、`rank_lt_of_gcd_pos`、`specialized_common_factor` | 结论 45 的纤维实例化（∃ G'∈F_U）未迁；结论 47（内蕴形式）未形式化；结论 48（有理见证）未形式化 |
| 05.01.03 | Section05_FibreGeometry/Subsection01_FibreStructure | partial | 05.01.02 | `accept_sound` | 取 D 为固定尺寸的 Sylvester 行列式。利用公共根证明 vanishes，再以不掉次的首成员排除特化退化。对可行纤维分别控制坏系数和坏特化点的网格计数，假设两个网格非空且独立抽取。 |
| 05.02.01 | Section05_FibreGeometry/Subsection02_BadSets | partial | 05.01.01、05.01.02 | `uniform_implies_pointwise` | 令 F 为非空相容纤维、K=ℂ，drops 表示所有最大子式消失。将子式按纤维变量展开以建立一致坏的系数判据。困难方向需使用 q>d′ 及共通方向假设，证明公共因子与纤维参数无关，再选其复根。 |
| 05.02.02 | Section05_FibreGeometry/Subsection02_BadSets | partial | 05.01.01、05.02.01 | `no_feasible_iff_subset` | 以常交维数层的子类型为 X。用系数判据描述坏集，在局部图卡上证明其闭性并粘合；再在相容层取补，最后在每个相交的不可约分支上应用非空开集稠密性。 |
| 05.03.01 | Section05_FibreGeometry/Subsection03_FixedRows | partial | 05.01.01 | `fixedRowFibre_nonempty_iff`、`fixedRowFibre_eq_coset`、`finrank_fixedRowDir` | 固定行模型（H_0/G_0/W_0）的实例化 |
| 05.03.02 | Section05_FibreGeometry/Subsection03_FixedRows | partial | 05.02.01、05.03.01 | `fixedIncidence` | 把 P 实例化为固定行约化铅笔。这里 v 是非零代表元；证明对非零标量不变后才下降到射影空间。用射影关联簇的维数严格小于自由行数排除移动根，再推出一致坏。维数假设必须在射影化后使用。 |
| 05.03.03 | Section05_FibreGeometry/Subsection03_FixedRows | partial | 05.01.01、05.02.01、05.02.02 | `example25_no_common_root` | 例 25 取文中的两个 1 阶子式并应用本引理，再验证相容性。例 23、24、26、27 分别建立显式矩阵，每次从最大子式给出 Bézout 证书或公共根；涉及闭性的例子还需证明参数族退化到所述极限点。 |
| 06.01.01 | Section06_Kronecker/Subsection01_GeometricReduction | partial | 00.01.02、00.03.01 | `kernel_le_of_preimage`、`outputInjection_mul_annihilator`、`outputInjection_annihilator_iff` | 用共享行对映射实例化 ρ。先建立可观测行空间 O 的像等于右块和，再证明完整原像等式，才可调用本引理。对块逐一计算秩增量差，分别排除正则块和左块贡献。 |
| 06.01.02 | Section06_Kronecker/Subsection01_GeometricReduction | partial | 06.01.01 | `sectionDimension` | 用非负分裂次数列表表示核丛，每个 O(e) 的全局截面维数为 e+1；利用直和对列表归纳。几何步骤需在 P¹ 上验证两次截面满射及核丛分裂，最后以正合列维数相减。 |
| 06.02.01 | Section06_Kronecker/Subsection02_Combinatorics | partial | 06.01.02 | `tight_union`、`tight_inter`、`hall_sup_of_tight` | 03.01.02 子丛表示与维数公式（未迁）；Rado 型完整选列判据（PinnedRado 未迁） |
| 06.02.02 | Section06_Kronecker/Subsection02_Combinatorics | partial | 06.02.01 | `hall_iff_prefix`、`hall_iff_prefix_columns`、`sup_eq_min` | 结论 68 的 c(e_j)/g(e_j)/D_det 计数形式；PinnedDP / PinnedMaxLast（DP 与最大末项压缩）未迁 |
| 06.02.03 | Section06_Kronecker/Subsection02_Combinatorics | partial | 06.02.02、06.02.01 | `PrefixState`、`LegalSuffix`、`legalSuffix_of_le_last`、`Allowed`、`Reachable`、`reachable_of_le_last`、`reachable_congr`、`mem_nextStates`、`mem_frontier`、`exists_dominant_compressed`、`nextStates_compress`、`compressedFrontier_eq`、`image_compressedFrontier_eq`、`prefix_sourceDimensions`、`traceback` | 从几何输入计算 c、g 和 D_det，并证明前缀测试与几何可行性等价；D_det 的商环公式和无穷远项 |
| 06.03.01 | Section06_Kronecker/Subsection03_RowSlotComplexity | partial | 06.01.02、06.02.03 | `exists_map_eq_finrank_of_le`、`finrank_comap_eq`、`union_sup` | 03.01.02 子丛表示（未迁）；03.02.03 动态规划（未迁）；行槽模型最小阶公式 |
| 06.03.02 | Section06_Kronecker/Subsection03_RowSlotComplexity | partial | 06.03.01 | `OrderConvention` | 对所有可达维数 w 取存在量词。固定行独立性分别实例化为 rank L₀=r₀ 与 rank [C;L₀]=p+r₀；提升商基给下端，核内补独立行给上端。另行与原始 q≤n 范围相交。 |
| 06.03.03 | Section06_Kronecker/Subsection03_RowSlotComplexity | partial | 06.01.02、06.02.03、06.03.01 | `bitBudget` | 先给各子程序定义按位成本，以 n 和最大输入系数位长 H₀ 统一支配。先乘调用次数、追踪跨轮高度，再以 budget_add 合并顺序执行的成本。行满秩与行槽的提升和回溯分别核算。 |
| 06.03.04 | Section06_Kronecker/Subsection03_RowSlotComplexity | partial | 06.02.03、06.03.01、06.03.03 | `truncateSlotMinimum`、`truncate_minimum_spec` | 用无界行槽算法的最小性与有理见证证明截回后的 OPT/FIND 正确。多项式位界需单独依赖行槽版位账本；在账本闭合前保留为候选。其他两种约定需搜索全部可达维数。 |
