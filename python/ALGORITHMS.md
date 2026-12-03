# 算法成果登记

| 算法 | 成果编号 | Lean 对应位置 | Python 入口 | 实现状态 | 检查方式 |
|---|---|---|---|---|---|
| 零自由行精确 DEC | 02.03.03（依赖 02.03.01） | `lean/Q1/Section02_FeasibilityCertificates/Subsection03_Certificates/R02_03_03_ExactDecision` | `paper_i/zero_free_rows/solver.py` | 完整（`r_0=q` 特殊情形；零压缩边界待回归） | `--demo` |
| 固定阶 DEC（Paper I Algorithm 1） | 03.02.01 | `lean/Q1/Section03_ParametricComplexity/Subsection02_FixedOrder/R03_02_01_FixedOrder` | `paper_i/fixed_order/solver.py` | 部分实现：图册 + 精确证书 + 有限搜索，缺完整实代数后端，可能返回 UNKNOWN | `--demo` |
| 固定参数 FPT DEC（Paper I Algorithm 2） | 03.03.01 | `lean/Q1/Section03_ParametricComplexity/Subsection03_Parametric/R03_03_01_Parametric`（占位，暂无 Lean） | `paper_i/parameterized/solver.py` | 部分实现：参数化约化 + 图册，默认只在 `grid=(-1,0,1)` 上搜索 | 直接运行 |
| Kronecker DEC/OPT/FIND | 06.03.01–06.03.04 | `lean/Q1/Section06_Kronecker/.../R06_03_01_RowSlotOrder` 等 | `kronecker/solver.py` | 完整实现（论文模型内）；DEC/OPT/FIND 尚未拆分为独立模块 | `--self-test`、`--example` |

## 状态定义

- **完整**：理论算法与现有实现一致，已有确定性检查；
- **部分**：核心步骤存在，但缺少完整后端或只覆盖有限搜索；
- **特殊情形**：只覆盖理论算法的明确子类；
- **未实现**：有数学成果但无对应程序。

## 来源

| 旧仓库 | 版本 | 采用内容 |
|---|---|---|
| `q1-functional-observer` | 本地 HEAD `ce4deb0`（参考 `77dcc30e`） | `verification/algorithms/paper_i/{decide,decide_r0,fpt}.py` 及依赖的 `common/exact_linear_algebra.py`、`common/polynomial_gcd.py`、`checkers/paper_i/cb_gram.py`、`checkers/observer/verify_candidate.py` |
| `q1-test-temp` | `a2b058f3` | `workspace/kronecker/verification/general_solver/q1_paper2_general.py`、`paper_ii_appendix_input.json`、`paper_ii_general_result.json` |

说明：旧仓库中 `Paper I/II` 仅作为来源记录；新目录按算法语义命名。
