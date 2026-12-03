# TODO_LEAN：06.02.01 固定分裂型的选列判据

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/06_Kronecker结构约化/06.02_组合判据与动态规划/06.02.01_固定分裂型的选列判据.md`。

- 当前状态：**partial**
- 已形式化：3 行；待补：3 行

## 已形式化

- 紧集对并封闭 ｜ `Q1.Section06_Kronecker.Subsection02_Combinatorics.R06_02_01_ColumnSelection.PinnedTightSets` ｜ 完整
- 紧集对交封闭 ｜ `同上` ｜ 完整
- 一个紧集给出 Hall 饱和 ｜ `同上` ｜ 完整

## 待补的 Lean 内容

- 结论 66 的完整选列判据（逐点 Hall + 最大紧集） ｜ — ｜ 未迁（需 `PinnedRado` 的 Rado/Hall 定理）
- 06.01.02 子丛表示与维数公式（未迁） ｜ — ｜ 未形式化（registry 登记）
- Rado 型完整选列判据（PinnedRado 未迁） ｜ — ｜ 未形式化（registry 登记）

## registry 登记的缺口

- 06.01.02 子丛表示与维数公式（未迁）
- Rado 型完整选列判据（PinnedRado 未迁）

## 已知困难与边界（摘自 §4.1/§4.2）

- 文档 §4 尚未给出具体边界；形式化时需补。

## 验收标准

- `lake build Q1.Section06_Kronecker.Subsection02_Combinatorics.R06_02_01_ColumnSelection.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 从已有声明接续

对选列数归纳，在非空真紧集存在时用 tight_union 和 hall_sup_of_tight 作限制与商空间归约；无真紧集时选择一列并验证余下 Hall 不等式。还需把逐点选列与全局多项式列区分开。
