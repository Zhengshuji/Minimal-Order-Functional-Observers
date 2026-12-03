# TODO_LEAN：06.02.01 固定分裂型的选列判据

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/Section06_Kronecker/Subsection02_Combinatorics/06.02.01_固定分裂型的选列判据.md`。

- 当前状态：**partial**
- 已形式化：3 行；待补：1 行

## 已形式化

- 紧集对并封闭 ｜ `Q1.Section06_Kronecker.Subsection02_Combinatorics.R06_02_01_ColumnSelection.PinnedTightSets` ｜ `tight_union`
- 紧集对交封闭 ｜ 同上 ｜ `tight_inter`
- 一个紧集给出 Hall 饱和 ｜ 同上 ｜ `hall_sup_of_tight`

## 待补的 Lean 内容

- 结论 66 的完整选列判据（逐点 Hall + 最大紧集） ｜ — ｜ —

## registry 登记的缺口

- 03.01.02 子丛表示与维数公式（未迁）
- Rado 型完整选列判据（PinnedRado 未迁）

## 验收标准

- `lake build Q1.Section05_FibreGeometry.Main`（或对应 Section 入口）通过；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`check_structure.py`、`check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。
