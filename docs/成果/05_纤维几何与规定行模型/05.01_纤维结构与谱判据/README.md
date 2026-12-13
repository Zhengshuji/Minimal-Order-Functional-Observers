# 05.01 纤维结构与谱判据

## 本节成果

- **05.01.01 自由行纤维的仿射结构。** 固定 $H$ 后，满足 $(5a)$ 的 $H_A$ 构成纤维
  $$
  \mathcal A(H)=\prod_{i=1}^{q}\bigl((H_iZ_S+T_{\ker})\cap U\bigr),
  $$
  其中 $Z_S$ 为切片代表矩阵，残差纤维为 $\mathcal F_U=\mathcal A(H)-HZ_S$。纤维或为空，或为仿射空间；非空判据为 $UZ_S\subseteq U+T_{\ker}$，维数为 $q\,a$。
- **05.01.02 纤维上的 gcd 判据。** 纤维中存在满足谱条件的点，当且仅当全部 $\omega\times\omega$ 子式在函数域上的 gcd 次数为 $0$；判据与坐标无关。有理见证的大小另见 05.05.01。
- **05.01.03 单边随机见证检验。** 固定一个最大子式，随机组合其余最大子式，再随机取纤维点，计算固定尺寸 Sylvester 行列式；坏纤维永不接受，好纤维以显式概率接受，接受时输出可验证的纤维点。

## 接口

| Result | Lean 模块 | 主要声明 |
|---|---|---|
| 05.01.01 | `lean/Q1/Section05_FibreGeometry/Subsection01_FibreStructure/R05_01_01_FreeRowFibre/Main.lean` | `fibre`、`mem_fibre`、`fibre_nonempty_iff`、`fibre_eq_coset`、`fibre_prod_nonempty_iff`、`fibre_prod_coset` |
| 05.01.02 | `lean/Q1/Section05_FibreGeometry/Subsection01_FibreStructure/R05_01_02_Criterion/Main.lean` | `le_rank_map_of_isUnit_gcd_minor`、`rank_lt_of_gcd_pos`、`specialized_common_factor`、`natDegree_map_eval_of_leadingCoeff_const` |
| 05.01.03 | `lean/Q1/Section05_FibreGeometry/Subsection01_FibreStructure/R05_01_03_OneSidedTest/Main.lean` | 可靠性框架与 resultant 公共根相关声明 |

- 05.01.01 的抽象纤维结构已形式化，具体矩阵桥接待核对。
- 05.01.02 的代数核心与特化引理已形式化；首一 gcd 的多项式性尚未形式化。
- 05.01.03 的可靠性框架已建立，一般组合引理与概率主定理待证。

- Subsection Tools：暂无
- Lean 入口：`lean/Q1/Section05_FibreGeometry/Subsection01_FibreStructure/Main.lean`

## 依赖

- **05.01.01**：依赖 00.01.02 的压缩判据与 00.02.02 的纤维/实现性。
- **05.01.02**：依赖 05.01.01 的纤维参数化。
- **05.01.03**：依赖 05.01.02 的 gcd 判据，并引用 Schwartz–Zippel。
