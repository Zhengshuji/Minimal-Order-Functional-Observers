# TODO_LEAN：06.02.02 前缀判据

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/Section06_Kronecker/Subsection02_Combinatorics/06.02.02_前缀判据.md`。

- 当前状态：**partial**
- 已形式化：3 行；待补：1 行

## 已形式化

- 嵌套族的交等于最小标签项 ｜ `Q1.Section06_Kronecker.Subsection02_Combinatorics.R06_02_02_PrefixCriterion.PinnedPrefix` ｜ `sup_eq_min`
- **Hall 型前缀判据** ｜ 同上 ｜ `hall_iff_prefix`
- 列形式（一般指标集） ｜ `...PinnedPrefixColumns` ｜ `hall_iff_prefix_columns`

## 待补的 Lean 内容

- 结论 68 的计数形式（`c(e_j)≥j` 与 `g(e_j)=j ⇒ Σ=D_det`） ｜ — ｜ —

## registry 登记的缺口

- 结论 68 的 c(e_j)/g(e_j)/D_det 计数形式
- PinnedDP / PinnedMaxLast（DP 与最大末项压缩）未迁

## 验收标准

- `lake build Q1.Section05_FibreGeometry.Main`（或对应 Section 入口）通过；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`check_structure.py`、`check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。
