# TODO_LEAN：05.02.02 分层闭性与不可行刻画

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/05_纤维几何与固定行模型/05.02_坏集与分层几何/05.02.02_分层闭性与不可行刻画.md`。

- 当前状态：**partial**
- 已形式化：1 行；待补：5 行

## 已形式化

- 证明起点 ｜ `no_feasible_iff_subset` ｜ 辅助声明已编译，主定理待证

## 待补的 Lean 内容

- 结论 54（层上闭性） ｜ — ｜ 未形式化（本条缺口）
- 结论 55（闭性定理） ｜ — ｜ 未形式化（本条缺口）
- 结论 56（不可行刻画） ｜ — ｜ 未形式化（本条缺口）
- 结论 57（列消失） ｜ — ｜ 未形式化（本条缺口）
- 结论 58（列相关） ｜ — ｜ 未形式化（本条缺口）

## registry 登记的缺口

- registry 未单独登记可枚举缺口（或缺口已并入上节）。

## 已知困难与边界（摘自 §4.1/§4.2）

- 五条结论均未形式化。
- 结论 54 的三步证明（多项式框架、齐次化与投影、拼装）是层上闭性的完整论证，不得压缩。
- 结论 57、58 是充分条件，不是必要条件；它们分别对应列消失与列相关两种掉秩机制。
- 结论 56 的稠密性只在不可约分支内成立，不能跨分支。

## 验收标准

- `lake build Q1.Section05_FibreGeometry.Subsection02_BadSets.R05_02_02_StratifiedClosure.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 从已有声明接续

入口为 `Q1.Section05_FibreGeometry.Subsection02_BadSets.R05_02_02_StratifiedClosure.Main`。

`no_feasible_iff_subset` 给出本条的起点。以常交维数层的子类型为 X。用系数判据描述坏集，在局部图卡上证明其闭性并粘合；再在相容层取补，最后在每个相交的不可约分支上应用非空开集稠密性。
