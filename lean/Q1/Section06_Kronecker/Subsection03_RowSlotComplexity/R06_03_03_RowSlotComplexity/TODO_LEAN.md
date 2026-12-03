# TODO_LEAN：06.03.03 位复杂度账本

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/06_Kronecker结构约化/06.03_行槽模型与复杂度/06.03.03_位复杂度账本.md`。

- 当前状态：**partial**
- 已形式化：1 行；待补：1 行

## 已形式化

- 证明起点 ｜ `bitBudget` ｜ 辅助声明已编译，主定理待证

## 待补的 Lean 内容

- 本条 ｜ — ｜ 未形式化（见审计记录）

## registry 登记的缺口

- registry 未单独登记可枚举缺口（或缺口已并入上节）。

## 已知困难与边界（摘自 §4.1/§4.2）

- 文档 §4 尚未给出具体边界；形式化时需补。

## 验收标准

- `lake build Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.R06_03_03_RowSlotComplexity.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 从已有声明接续

入口为 `Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.R06_03_03_RowSlotComplexity.Main`。

`bitBudget` 给出本条的起点。先给各子程序定义按位成本，以 n 和最大输入系数位长 H₀ 统一支配。先乘调用次数、追踪跨轮高度，再以 budget_add 合并顺序执行的成本。行满秩与行槽的提升和回溯分别核算。

用位长 bᵢ 建立跨轮递推并求解；仅有 bᵢ₊₁≤n·bᵢ 会允许指数增长。总成本应累计各轮费用。
