# 05.01 纤维结构与谱判据

- 05.01.01 自由行纤维的仿射结构：`05.01.01_自由行纤维的仿射结构.md` —— 纤维定理（Proposition 1）。
- 05.01.02 纤维上的 gcd 判据：`05.01.02_纤维上的gcd判据.md` —— gcd 判据与有理见证。
- 05.01.03 单边随机见证检验：`05.01.03_单边随机见证检验.md` —— 单边随机见证检验（Lemma 1、Proposition 3）。

## 接口

| Result | 核心接口 | Lean 入口 |
|---|---|---|
| 05.01.01 | `fibre`、`mem_fibre`、`fibre_nonempty_iff`、`fibre_eq_coset`、`fibre_prod_nonempty_iff`、`fibre_prod_coset` | `R05_01_01_FreeRowFibre.Main` |
| 05.01.02 | `le_rank_map_of_isUnit_gcd_minor`、`rank_lt_of_gcd_pos`、`specialized_common_factor`、`natDegree_map_eval_of_leadingCoeff_const` | `R05_01_02_Criterion.Main` |
| 05.01.03 | 未形式化 | — |

- Subsection Tools：暂无
- Lean 入口：`lean/Q1/Section05_FibreGeometry/05.01_纤维结构与谱判据/Main.lean`
