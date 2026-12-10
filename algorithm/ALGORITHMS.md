# 算法与理论成果对照

本文件给出函数级对应；Section/Subsection 级总表见 [README.md](README.md)。

## 00 原始问题的等价变形

| 结果 | 函数 / 模块 | 说明 |
|---|---|---|
| 00.01.01 秩恒等式 | `shared/sympy_linear_algebra.py`：`rank`, `columns` | 基础秩运算 |
| 00.01.02 压缩判据 | `Section00_EquivalentReformulation/Subsection01_Compression/r00_01_02_compression.py`：`compress` | 返回 `N, H, H_A, M` |
| 00.02.01 可达行对 | `shared/sympy_linear_algebra.py`：`row_basis` | 行空间基 |
| 00.02.02 夹逼与可实现性 | — | 无独立算法（由 06 使用） |
| 00.03 投影与结构界 | — | 无独立算法 |

## 02 可行性判定与证书

| 结果 | 函数 / 模块 | 说明 |
|---|---|---|
| 02.03.02 Gram 证书 | `Subsection03_Certificates/r02_03_02_gram_certificate.py`：`gram_from_K`, `gram_from_minors`, `gram_certificate` | 同时实现 02.02.03 的 Cauchy–Binet 形式 |
| 02.03.03 零自由行精确判定 | `Subsection03_Certificates/r02_03_03_zero_free_rows.py`：`solve_exact`, `decide_r0` | 含 02.03.01 的五条等价 |
| 02.01.01 秩一致判据 | `shared/exact_linear_algebra.py` | 精确秩/消元工具 |
| 02.02.01–02 Bézout/窗口 | `shared/polynomial.py` | 多项式工具 |
| 02.04.01 有理基位长 | — | 纯理论 |

## 03 参数化与复杂度

| 结果 | 函数 / 模块 | 说明 |
|---|---|---|
| 03.02.01 固定阶判定 | `Subsection02_FixedOrder/r03_02_01_fixed_order.py` | 保留 `UNKNOWN` 语义 |
| 03.03.01 FPT 判定 | `Subsection03_Parametric/r03_03_01_fpt.py` | 保留 `UNKNOWN` 语义 |
| 02.04.02 输入派生数据与压缩数据的位长界 | — | 纯理论 |
| 03.01.02–03.01.04 判定系统的规模界 | — | 纯理论 |
| 03.03.02 ∃ℝ 归属 | — | 纯理论 |

## 04 最小阶与构造

| 结果 | 函数 / 模块 | 说明 |
|---|---|---|
| 04.01.01 最小阶定理 | —（由 06 的 DP 承担） | 可执行部分在 06.02/06.03 |
| 04.02.01 谱下界 | `Section04_MinimalOrder/Subsection02_SpectralBounds/r04_02_01_spectral_bound.py`：`spectral_lower_bound` | 两次秩；`W0=0` 时 `valid=False` |
| 04.02.02 紧性判据 | — | 无独立算法 |
| 04.03.01 判定接口 | `Section06_Kronecker/main.py`：`solve_instance` | DEC→OPT 接口 |
| 04.03.02 观测器构造 | — | 未实现 |

## 06 Kronecker 结构约化

| 结果 | 函数 / 模块 | 说明 |
|---|---|---|
| 06.01.01 原始压缩与右块提取 | `Subsection01_GeometricReduction/r06_01_01_reduction.py`：`observability_staircase`, `right_block_lengths`, `coefficient_system`, `filtered_coefficient_chains` | 标准坐标与核链 |
| 06.02.01 固定分裂型选列 | `Subsection02_Combinatorics/r06_02_01_fixed_type.py`：`rank_strata`, `independent_representatives`, `representatives_at_roots`, `full_column_rank_everywhere` | 秩分层与拟阵交 |
| 06.02.02 前缀判据 | `Subsection02_Combinatorics/r06_02_03_dp.py`：`Sections.profile` | 与 DP 共用 |
| 06.02.03 动态规划 | `Subsection02_Combinatorics/r06_02_03_dp.py`：`Sections.splitting_layers`, `Sections.dimensions` | 可达维数与分裂型 |
| 06.03.01 行槽最小阶 | `Subsection03_RowSlotComplexity/r06_03_01_min_order.py`：`solve_row_slots`, `solve_full_rank` | 最小阶与阶谱 |
| 06.03.02 三种阶数约定 / 见证提升 | `Subsection03_RowSlotComplexity/r06_03_02_witness_recovery.py`：`lift`, `verify_observer` | 提升与原始条件验证 |
| 06.03.03 位复杂度账本 | — | 候选理论结果，无算法 |
| 06.03.04 主定理 | `main.py`：`solve_instance`, `run_self_tests`, `main` | DEC/OPT/FIND 编排 |

## 与软件仓库的对应

| 本目录 | `DP-min-functional-observer` |
|---|---|
| `Section06_Kronecker/Subsection01.../r06_01_01_reduction.py` | `kronecker/reduction.py` |
| `Section06_Kronecker/Subsection02.../r06_02_01_fixed_type.py` | `kronecker/selection.py` |
| `Section06_Kronecker/Subsection02.../r06_02_03_dp.py` | `kronecker/sections.py` |
| `Section06_Kronecker/Subsection03.../r06_03_01_min_order.py` | `kronecker/solver.py` |
| `shared/sympy_linear_algebra.py` | `core.py` |
| `Section02.../r02_03_02_gram_certificate.py` | （软件未移植） |
| `Section03.../r03_02_01_fixed_order.py` | （软件未移植） |

软件仓库的模块划分服务于 API 与维护；本目录的划分服务于理论对照。两边不共享 import，只共享算例与验证口径。
