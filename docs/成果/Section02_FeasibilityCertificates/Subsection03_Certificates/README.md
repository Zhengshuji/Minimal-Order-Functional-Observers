# 02.03 证书与精确判定

- 02.03.01 零自由行铅笔的五条等价：`02.03.01_零自由行铅笔的五条等价.md` —— 结论 24（零自由行铅笔的五条等价）。
- 02.03.02 Gram 证书：`02.03.02_Gram 证书.md` —— 结论 13（Gram 证书）。
- 02.03.03 零自由行的精确有理判定：`02.03.03_零自由行的精确有理判定.md` —— 结论 25（Proposition 4）。

## 接口

| Result | 核心接口 | Lean 入口 |
|---|---|---|
| 02.03.01 | `BasisExtraction`、`maximalMinor`、`eval_maximalMinor`、`rank_eq_iff_exists_det_submatrix_ne_zero`、`spectral_iff_minors`、`claim16_i_iff_iii` | `R02_03_01_ZeroFreeRows.Main` |
| 02.03.02 | `rowSpace_eq_range_transpose`、`range_transpose_mul_self`、`gram_certificate`、`exists_bezout_iff_mem_rowSpace_window`、`no_common_complex_root_of_mem_rowSpace_window`、`mem_rowSpace_window_of_no_common_complex_root` | `R02_03_02_GramCertificate.Main` |
| 02.03.03 | `DEC`、`DEC_iff_compressed`、`DECℂ`、`DEC_complex_iff_compressed`、`exists_mulVec_eq_iff_mem_rowSpace`、`exists_mulVec_eq_iff_rank_fromRows` | `R02_03_03_ExactDecision.Main` |

- Subsection Tools：暂无
- Lean 入口：`lean/Q1/Section02_FeasibilityCertificates/Subsection03_Certificates/Main.lean`
