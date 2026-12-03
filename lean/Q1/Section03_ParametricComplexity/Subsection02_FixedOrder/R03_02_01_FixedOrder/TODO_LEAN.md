# TODO_LEAN：03.02.01 固定阶判定与多项式时间上界

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/Section03_ParametricComplexity/Subsection02_FixedOrder/03.02.01_固定阶判定与多项式时间上界.md`。

- 当前状态：**partial**
- 已形式化：3 行；待补：2 行

## 已形式化

- 图卡个数上界 ｜ `Q1.Section03_ParametricComplexity.Subsection02_FixedOrder.R03_02_01_FixedOrder.ChartCount` ｜ `chart_count_le`、`chart_count_le_pow`
- 指数复合 ｜ 同上 ｜ `exp_compose`
- `β ≤ 240 q n^5 L` 的多项式上界 ｜ 同上 ｜ `beta_le_L_pow`

## 待补的 Lean 内容

- 图卡计数到算法复杂度（定理 1 的界） ｜ — ｜ —
- pivot chart 数据 ｜ — ｜ —

## registry 登记的缺口

- 02.04.01 的有理 chart 数据实例化
- 定理 1 的整体复杂度界（依赖 03.01.01 的 β 与 02.04.01 的 chart 数据）
- pivot chart 数据（PivotChartData）

## 验收标准

- `lake build Q1.Section05_FibreGeometry.Main`（或对应 Section 入口）通过；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`check_structure.py`、`check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。
