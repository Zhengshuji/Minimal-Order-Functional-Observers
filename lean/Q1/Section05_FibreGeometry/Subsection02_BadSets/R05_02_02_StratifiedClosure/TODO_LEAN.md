# TODO_LEAN：05.02.02 分层闭性与不可行刻画

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/Section05_FibreGeometry/Subsection02_BadSets/05.02.02_分层闭性与不可行刻画.md`。

- 当前状态：**无 Lean 条目**
- 已形式化：0 行；待补：5 行

## 待补的 Lean 内容

- 结论 54（层上闭性） ｜ — ｜ —
- 结论 55（闭性定理） ｜ — ｜ —
- 结论 56（不可行刻画） ｜ — ｜ —
- 结论 57（列消失） ｜ — ｜ —
- 结论 58（列相关） ｜ — ｜ —

## 已知困难与边界（摘自 §4.2）

- **闭性只在层上.** 整体 $\mathrm{Gr}(d',k)$ 上的闭性为假（例 27），不能把层内闭当作整体闭。
- **$a$ 的跳跃.** 层是局部闭的，$a$ 变化的轨迹是公共边界；结论 56 只在固定 $a$ 上陈述。
- **$q=d'$.** 此时整层坏（引用 Paper I），结论 55 需要 $q>d'$。
- **$\mathcal B$ 不必薄.** 例 24 说明坏点可以不是内点，且 $\mathcal B$ 可以有非空内部。
- **$a\ge1$.** 结论 56 的证明使用 $a\ge1$；$a=0$ 时相容集为空，结论按定义成立，但不提供可行点信息。
- 五条结论均未形式化。

## 验收标准

- `lake build Q1.Section05_FibreGeometry.Main`（或对应 Section 入口）通过；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`check_structure.py`、`check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。
