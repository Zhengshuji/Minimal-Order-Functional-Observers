# 02.02 谱条件的有限形式

- 02.02.01 Bézout 次数界：`02.02.01_Bézout 次数界.md` —— 结论 11（Bézout 次数界）。
- 02.02.02 次数窗口矩阵：`02.02.02_次数窗口矩阵.md` —— （见文档 2.4）
- 02.02.03 Cauchy–Binet 压缩：`02.02.03_Cauchy–Binet 压缩.md` —— （见文档 2.4）

## 接口

| Result | 核心接口 | Lean 入口 |
|---|---|---|
| 02.02.01 | `exists_ne_zero_linearCombination`、`exists_ne_zero_with_finite_roots`、`isCoprime_of_no_common_root`、`exists_bezout_deg_lt`、`exists_apply_ne_zero`、`exists_forall_apply_ne_zero` | `R02_02_01_BezoutBound.Main` |
| 02.02.02 | `windowMatrix`、`windowMatrix_apply`、`windowMatrix_row`、`natDegree_X_pow_mul_le`、`rowSpace_windowMatrix_eq_span_shift`、`windowSet` | `R02_02_02_WindowMatrix.Main` |
| 02.02.03 | `maximalMinor`、`eval_maximalMinor`、`selectedCols`、`rowEmb`、`colEmb`、`gramKernelEval` | `R02_02_03_GramKernel.Main` |

- Subsection Tools：暂无
- Lean 入口：`lean/Q1/Section02_FeasibilityCertificates/Subsection02_SpectralForms/Main.lean`
