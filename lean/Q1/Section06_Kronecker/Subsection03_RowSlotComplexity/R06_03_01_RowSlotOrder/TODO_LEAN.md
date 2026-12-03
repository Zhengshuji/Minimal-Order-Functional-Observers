# TODO_LEAN：06.03.01 行槽模型的最小阶

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/Section06_Kronecker/Subsection03_RowSlotComplexity/06.03.01_行槽模型的最小阶.md`。

- 当前状态：**partial**
- 已形式化：3 行；待补：1 行

## 已形式化

- 秩剩余基本引理 ｜ `Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.R06_03_01_RowSlotOrder.PinnedRankSurplus` ｜ `union_sup`、`finrank_comap_subtype_of_le`、`finrank_map_mkQ_add`
- 映射秩与核的维数关系 ｜ `...PinnedOrder` ｜ `finrank_le_map_add_ker`、`finrank_map_le`、`finrank_comap_eq`
- 达到给定秩的映射存在性 ｜ 同上 ｜ `exists_map_eq_finrank_of_le`、`exists_le_finrank_eq`

## 待补的 Lean 内容

- 行槽模型最小阶公式 ｜ — ｜ —

## registry 登记的缺口

- 03.01.02 子丛表示（未迁）
- 03.02.03 动态规划（未迁）
- 行槽模型最小阶公式

## 验收标准

- `lake build Q1.Section05_FibreGeometry.Main`（或对应 Section 入口）通过；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`check_structure.py`、`check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。
