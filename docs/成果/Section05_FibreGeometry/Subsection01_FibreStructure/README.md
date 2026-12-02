# 05.01 纤维的仿射结构

- 05.01.01 自由行纤维的仿射结构：`05.01.01_自由行纤维的仿射结构.md` —— （见文档 2.4）
- 05.01.02 纤维上的判据与特化引理：`05.01.02_纤维上的判据与特化引理.md` —— （见文档 2.4）
- 05.01.03 内蕴形式与有理见证：`05.01.03_内蕴形式与有理见证.md` —— 结论 47（内蕴形式）。
- 05.01.04 单边随机检验：`05.01.04_单边随机检验.md` —— 结论 49（单边检验）。

## 接口

| Result | 核心接口 | Lean 入口 |
|---|---|---|
| 05.01.01 | `fibre`、`mem_fibre`、`fibre_nonempty_iff`、`fibre_eq_coset`、`fibre_prod_nonempty_iff`、`fibre_prod_coset` | `R05_01_01_FreeRowFibre.Main` |
| 05.01.02 | `RankMinor`、`eval_det_submatrix`、`exists_submatrix_det_ne_zero_of_le_rank`、`le_rank_of_det_submatrix_ne_zero`、`GcdRoot`、`Necessity` | `R05_01_02_Criterion.Main` |
| 05.01.03 | 未形式化 | — |
| 05.01.04 | 未形式化 | — |

- Subsection Tools：暂无
- Lean 入口：`lean/Q1/Section05_FibreGeometry/Subsection01_FibreStructure/Main.lean`
