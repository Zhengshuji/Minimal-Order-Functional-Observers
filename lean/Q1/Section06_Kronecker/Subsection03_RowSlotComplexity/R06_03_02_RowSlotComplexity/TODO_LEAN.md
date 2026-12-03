# TODO_LEAN：06.03.02 三种阶数约定

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/06_Kronecker结构约化/06.03_行槽模型与复杂度/06.03.02_三种阶数约定.md`。

- 当前状态：**partial**
- 已形式化：1 行；待补：1 行

## 已形式化

- 证明起点 ｜ `OrderConvention` ｜ 辅助声明已编译，主定理待证
- 行槽接受条件与单调性 ｜ `acceptsDimension_slot_iff`、`acceptsDimension_slot_succ`、`acceptsDimension_independentRows_imp_slot` ｜ 已形式化（部分）

## 待补的 Lean 内容

- 本条 ｜ — ｜ 未形式化（见审计记录）

## registry 登记的缺口

- registry 未单独登记可枚举缺口（或缺口已并入上节）。

## 已知困难与边界（摘自 §4.1/§4.2）

- 文档 §4 尚未给出具体边界；形式化时需补。

## 验收标准

- `lake build Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.R06_03_02_RowSlotComplexity.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 从已有声明接续

入口为 `Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.R06_03_02_RowSlotComplexity.Main`。

`OrderConvention` 给出本条的起点。对所有可达维数 w 取存在量词。固定行独立性分别实例化为 rank L₀=r₀ 与 rank [C;L₀]=p+r₀；提升商基给下端，核内补独立行给上端。另行与原始 q≤n 范围相交。
