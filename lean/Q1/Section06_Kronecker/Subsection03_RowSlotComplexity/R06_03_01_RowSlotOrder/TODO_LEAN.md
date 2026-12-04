# TODO_LEAN：06.03.01 行槽模型的最小阶

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/06_Kronecker结构约化/06.03_行槽模型与复杂度/06.03.01_行槽模型的最小阶.md`。

- 当前状态：**partial**
- 待补：3 行


## 待补的 Lean 内容

- 行槽模型最小阶公式（维数/行数形式） ｜ `...SlotMinimum` / `slot_cost`、`slot_min_formula`、`min_slotCost` ｜ 完整（DP 侧未接）
- 06.01.02 子丛表示的 Lean 接口 ｜ — ｜ 未形式化（registry 登记）
- 06.02.03 动态规划接续 ｜ — ｜ 未形式化（registry 登记）

## registry 登记的缺口

- 06.01.02 子丛表示的 Lean 接口
- 06.02.03 动态规划接续
- 行槽模型最小阶公式

## 已知困难与边界（摘自 §4.1/§4.2）

- 实施边界及验收见下节。

## 验收标准

- `lake build Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.R06_03_01_RowSlotOrder.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 实施顺序

用 slot_min_formula 和 min_slotCost 接 DP 的可达维数等价，区分固定行数 r₀ 和 s₀=finrank (L₀.map ρ)，允许固定行相关。FIND 需一般固定型判定器。迁入旧单块斜率引理，证书按单个参数块计次，D=0 时 B≥1。以各标签剩余维数减一的和作终止度量，用 Fin (B+1) 搜索保留全频率可行的候选。最终取每条直线非零基，从 W/W₀ 提升自由行并按预算补零。

## 目标声明草图

下列签名用于确定接口。辅助谓词及实参按对应模块补齐。

```text
shrink_step : Feasible spaces → HasNonLineFactor spaces → ∃ c : Fin (B+1), Feasible (shrink spaces c)
find_slot_spec : CorrectSlotFind input (findSlot input)
```

先在对应成果 Main 中验收中间声明的假设、量词和输出，再用 #print axioms 检查依赖。条件性声明保留实际未完成的几何或成本接口为显式假设，通过后同步登记正文覆盖表及 results.json。
