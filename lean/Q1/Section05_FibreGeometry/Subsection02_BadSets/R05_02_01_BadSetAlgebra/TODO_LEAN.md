# TODO_LEAN：05.02.01 坏集的代数刻画与固定谱因子

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/Section05_FibreGeometry/Subsection02_BadSets/05.02.01_坏集的代数刻画与固定谱因子.md`。

- 当前状态：**无 Lean 条目**
- 已形式化：0 行；待补：3 行

## 待补的 Lean 内容

- 结论 51（每点坏） ｜ — ｜ —
- 结论 52（系数判据） ｜ — ｜ —
- 结论 53（固定谱因子） ｜ — ｜ —

## 已知困难与边界（摘自 §4.2）

- **$q=d'$.** 此时整层都坏（方铅笔论证，引用 Paper I），结论 53 的 $q>d'$ 不能去掉。
- **共通方向假设.** 结论 53 需要纤维方向对所有行共通；在固定行模型中需要附加条件（05.03.02 的 $\dim\mathcal B_0<r$）。
- **$A$ 的有限性.** 依赖 $\det X_I\ne0$ 的选取；若 $X$ 的列不独立（$d'$ 非满秩），需先取满列秩子式。
- **$g$ 的常数化只给存在性.** 证明说明 $g$ 的系数在稠密开集上有限多值，从而为常数，但未给出计算 $g$ 的算法。
- 三条结论均未形式化。
- 结论 53 的 incidence 维数论证是本 Section 的核心长证明；合并/改写时不得压缩。

## 验收标准

- `lake build Q1.Section05_FibreGeometry.Main`（或对应 Section 入口）通过；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`check_structure.py`、`check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。
