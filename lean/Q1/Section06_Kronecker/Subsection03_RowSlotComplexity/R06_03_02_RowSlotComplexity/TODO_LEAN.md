# TODO_LEAN：06.03.02 三种阶数约定

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/06_Kronecker结构约化/06.03_行槽模型与复杂度/06.03.02_三种阶数约定.md`。

- 当前状态：**partial**
- 待补：1 行


## 待补的 Lean 内容

- 本条 ｜ — ｜ 未形式化（见审计记录）

## registry 登记的缺口

- registry 未单独登记可枚举缺口（或缺口已并入上节）。

## 已知困难与边界（摘自 §4.1/§4.2）

- 实施边界及验收见下节。

## 验收标准

- `lake build Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.R06_03_02_RowSlotComplexity.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 实施顺序

迁入旧 pinned_lift_iff，实例化 A=row L₀、B=ker ρ、C=comap ρ W。用和形式写上下界，避免 Nat 减法截断。把给定独立行扩为所得行空间的一组基。输出独立在输出行空间的商中重复，在 row C_y≤ker ρ 下转回 q+p≤w+κ。三种模型各自证明 acceptsDimension 与对应原始矩阵见证等价。

先在对应成果 Main 中验收中间声明的假设、量词和输出，再用 #print axioms 检查依赖。条件性声明保留实际未完成的几何或成本接口为显式假设，通过后同步登记正文覆盖表及 results.json。
