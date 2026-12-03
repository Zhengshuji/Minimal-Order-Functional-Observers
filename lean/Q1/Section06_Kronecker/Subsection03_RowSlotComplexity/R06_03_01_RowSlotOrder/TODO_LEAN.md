# TODO_LEAN：06.03.01 行槽模型的最小阶

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/06_Kronecker结构约化/06.03_行槽模型与复杂度/06.03.01_行槽模型的最小阶.md`。

- 当前状态：**partial**
- 已形式化：3 行；待补：3 行

## 已形式化

- 秩剩余基本引理 ｜ `Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.R06_03_01_RowSlotOrder.PinnedRankSurplus` ｜ 完整
- 映射秩与核的维数关系 ｜ `...PinnedOrder` ｜ 完整
- 达到给定秩的映射存在性 ｜ `同上` ｜ 完整

## 待补的 Lean 内容

- 行槽模型最小阶公式（维数/行数形式） ｜ `...SlotMinimum` / `slot_cost`、`slot_min_formula`、`min_slotCost` ｜ 完整（DP 侧未接）
- 06.01.02 子丛表示（未迁） ｜ — ｜ 未形式化（registry 登记）
- 06.02.03 动态规划（未迁） ｜ — ｜ 未形式化（registry 登记）

## registry 登记的缺口

- 06.01.02 子丛表示（未迁）
- 06.02.03 动态规划（未迁）
- 行槽模型最小阶公式

## 已知困难与边界（摘自 §4.1/§4.2）

- 文档 §4 尚未给出具体边界；形式化时需补。

## 验收标准

- `lake build Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.R06_03_01_RowSlotOrder.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 从已有声明接续

从可达分裂型计算 w，再用 W/W₀ 的基和 exists_map_eq_finrank_of_le 做逐行提升。用反向维数不等式证明每个可行见证至少有 w−s₀ 个自由行；对全部可达 w 取最小值，并处理集合为空。
