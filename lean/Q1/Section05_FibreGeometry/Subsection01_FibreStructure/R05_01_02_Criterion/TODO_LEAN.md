# TODO_LEAN：05.01.02 纤维上的gcd判据

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/Section05_FibreGeometry/Subsection01_FibreStructure/05.01.02_纤维上的gcd判据.md`。

- 当前状态：**partial**
- 已形式化：5 行；待补：3 行

## 已形式化

- 子式求值与秩–子式判据 ｜ `...R05_01_02_Criterion.MinorEval` / `RankMinor` ｜ `eval_det_submatrix`、`exists_submatrix_det_ne_zero_of_le_rank`、`le_rank_of_det_submatrix_ne_zero`
- 族 gcd 与公共根 ｜ `...FamilyGcd` / `GcdRoot` / `Necessity` ｜ `gcd_ne_zero`、`gcd_eq_one_iff_no_common_root`、`exists_common_root_of_divisor`
- 判据充分方向 ｜ `...Criterion` ｜ `le_rank_map_of_isUnit_gcd_minor`
- 判据必要方向 ｜ `...CriterionNecessity` / `Gauss` ｜ `rank_lt_of_gcd_pos`
- 结论 46（特化引理） ｜ `...Specialize` ｜ `natDegree_map_eval_of_leadingCoeff_const`、`map_dvd_of_dvd`、`specialized_common_factor`

## 待补的 Lean 内容

- 结论 45 的纤维实例化（$\exists G'\in\mathcal F_U$、$F=\mathbb C(y)$ 与纤维参数化对接） ｜ — ｜ —
- 结论 47（内蕴形式） ｜ — ｜ —
- 结论 48（有理见证） ｜ — ｜ —

## registry 登记的缺口

- 结论 45 的纤维实例化（∃ G'∈F_U）未迁
- 结论 47（内蕴形式）未形式化
- 结论 48（有理见证）未形式化

## 已知困难与边界（摘自 §4.2）

- **$t\le1$ 的代数点.** 此时可行的 $U$ 可能只在代数扩域上有定义，见证可以是代数的，没有高度界；结论 48 不覆盖这种情形。
- **$H_D$ 的高度.** 结论 48 只给出"位长由输入长度、$d'$ 与 $H_D$ 控制"，用输入长度界定 $H_D$ 的界未证明；这是本条的公开缺口。
- **判据的函数域依赖.** 结论 45 的 gcd 在 $F$ 中计算，$F$ 依赖参数化；结论 47 说明结果不依赖参数化，但 Lean 侧的"$F$ 与纤维参数化对接"尚未完成。
- **$d'=0$.** 此时纤维为空或全空间，判据按 05.01.01 的退化情形处理。
- 结论 45 的代数核心（子式求值、gcd 判据两方向、特化引理）已形式化；"$\exists G'\in\mathcal F_U$"的纤维实例化未迁。
- 结论 47、48 完全未形式化。

## 验收标准

- `lake build Q1.Section05_FibreGeometry.Main`（或对应 Section 入口）通过；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`check_structure.py`、`check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。
