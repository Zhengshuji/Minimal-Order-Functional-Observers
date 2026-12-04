# algorithm：成果树的算法实现

本目录是 `docs/成果` 的**研究型参考实现**，不是软件产品。产品级实现与 API 在独立仓库
[`DP-min-functional-observer`](https://github.com/Zhengshuji/DP-min-functional-observer)；
本目录只追求一件事：让每个算法模块与理论成果一一对应。

## 三层对应

| 层级 | 数学成果 | 本目录 |
|---|---|---|
| Section | 一组相关结果 | 一个包，含完整算法入口（若存在） |
| Subsection | 一组具体结果 | 一个子包（`__init__.py`） |
| Result | 定理 / 引理 / 判据 | 与 `__init__.py` 平级的 `rXX_YY_ZZ_*.py` 模块 |

目录名与 Lean 的 `lean/Q1/Section.../Subsection...` 保持一致；模块名小写，`r` 前缀保留成果编号。

## 运行

在仓库根目录运行（`algorithm` 是包）：

```bash
python -m algorithm.Section06_Kronecker.main --self-test
python -m algorithm.Section06_Kronecker.main --example
python -m algorithm.Section06_Kronecker.main examples/systems/fernando_2026b.json --mode row-slots
```

输入 JSON：`{"A": ..., "C": ..., "L0": ..., "q": 4, "model": "row-slots"}`；`q` 省略时计算 OPT。
模型名：`row-slots`、`row-full-rank`、`output-independent`。

## 目录与成果对照

| Section / Subsection | 对应结果 | 模块 | 状态 |
|---|---|---|---|
| 00.01 Compression | 00.01.02 压缩判据 | `Subsection01_Compression/r00_01_02_compression.py` | 已实现 |
| 00.02 Subspaces | 00.02.01–02 | `shared/sympy_linear_algebra.py`（秩、行基） | 工具 |
| 00.03 Projections | 00.03.01–03 | — | 无独立算法 |
| 02.03 Certificates | 02.03.02 Gram 证书（含 02.02.03 Cauchy–Binet） | `Subsection03_Certificates/r02_03_02_gram_certificate.py` | 已实现 |
| 02.03 Certificates | 02.03.03 零自由行判定（含 02.03.01） | `Subsection03_Certificates/r02_03_03_zero_free_rows.py` | 已实现 |
| 02.01 / 02.02 / 02.04 | 秩一致、Bézout/窗口、有理基位长 | `shared/` 与理论 | 工具/无独立算法 |
| 03.02 FixedOrder | 03.02.01 固定阶判定 | `Subsection02_FixedOrder/r03_02_01_fixed_order.py` | 部分实现（`UNKNOWN` 语义） |
| 03.03 Parametric | 03.03.01 FPT 判定 | `Subsection03_Parametric/r03_03_01_fpt.py` | 部分实现 |
| 03.01 / 03.03.02 | 规模界、∃ℝ 归属 | — | 无独立算法 |
| 04 MinimalOrder | 04.02.01 谱下界 | `Subsection02_SpectralBounds/r04_02_01_spectral_bound.py` | 已实现（其余见 docs） |
| 05 FibreGeometry | 05.01–05.03 | — | 暂无实现（理论成果见 docs） |
| 06.01 GeometricReduction | 06.01.01 右块提取 | `Subsection01_GeometricReduction/r06_01_01_reduction.py` | 已实现 |
| 06.02 Combinatorics | 06.02.01 固定型选列 | `Subsection02_Combinatorics/r06_02_01_fixed_type.py` | 已实现 |
| 06.02 Combinatorics | 06.02.02 前缀 / 06.02.03 DP | `Subsection02_Combinatorics/r06_02_03_dp.py` | 已实现（同一 `Sections` 类） |
| 06.03 RowSlotComplexity | 06.03.01 行槽最小阶 | `Subsection03_RowSlotComplexity/r06_03_01_min_order.py` | 已实现 |
| 06.03 RowSlotComplexity | 06.03.02 见证提升 / 原始条件验证 | `Subsection03_RowSlotComplexity/r06_03_02_witness_recovery.py` | 已实现 |
| 06.03 RowSlotComplexity | 06.03.03 位账本 | — | 纯理论（候选） |
| 06.03 RowSlotComplexity | 06.03.04 主定理 | `main.py` | 入口/编排 |

只给**确有算法内容**的结果建模块；没有代码的结果在表中注明“无独立算法”。

## Shared

`shared/` 只放被多个 Section 使用、且不属于某个具体 Result 的工具：

- `exact_linear_algebra.py`：Fraction 版精确线性代数；
- `sympy_linear_algebra.py`：SymPy 版输入/秩/行基（00、06 共用）；
- `polynomial.py`：多项式 gcd / Bézout 相关工具；
- `verify_candidate.py`：候选见证的原始条件复核。

## 与软件仓库的关系

两者数学上同源、实现上独立：

- 本目录按 **Section/Subsection/Result** 组织，便于对照理论；
- `DP-min-functional-observer` 按 **API/维护** 组织，便于发布与测试；
- 共同算例放在 `examples/systems/`，用同一 8 维实例做差分对照。

## 检查

```bash
python algorithm/tests/smoke.py          # 导入 + 压缩 + Kronecker 自检
python -m compileall -q algorithm
```

CI 见 `.github/workflows/python.yml`：在 Python 3.10/3.11/3.12 上编译、冒烟、跑
Kronecker 自检/算例与 Paper I 的三个演示入口。
