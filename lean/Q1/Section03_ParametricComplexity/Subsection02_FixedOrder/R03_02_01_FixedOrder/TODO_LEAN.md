# TODO_LEAN：03.02.01 固定阶判定与多项式时间上界

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/03_参数化与复杂度/03.02_固定阶多项式判定/03.02.01_固定阶判定与多项式时间上界.md`。

- 当前状态：**partial**
- 已形式化：3 行；待补：3 行

## 已形式化

- 图卡个数上界 ｜ `Q1.Section03_ParametricComplexity.Subsection02_FixedOrder.R03_02_01_FixedOrder.ChartCount` ｜ 完整
- 指数复合 ｜ `同上` ｜ 完整
- `β ≤ 240 q n^5 L` 的多项式上界 ｜ `同上` ｜ 完整

## 待补的 Lean 内容

- 图卡计数到算法复杂度（定理 1 的界） ｜ — ｜ 未迁
- pivot chart 数据 ｜ — ｜ 未迁（旧 `PivotChartData`，依赖 `PivotFactorization`）
- 02.04.01 的有理 chart 数据实例化 ｜ — ｜ 未形式化（registry 登记）

## registry 登记的缺口

- 02.04.01 的有理 chart 数据实例化
- pivot chart 数据（PivotChartData）

## 已知困难与边界（摘自 §4.1/§4.2）

- **未形式化项**：Theorem 1 的整体复杂度界与 pivot chart 数据未迁到 Lean；3.2 只覆盖图卡计数、指数复合与 $\beta$ 的位长界。
- **上界而非实现**：$\mathcal L^{O(q^2)}$ 是位操作上界，本条不给出可运行实现或实测常数；$\beta\le240q\,n^5\mathcal L$ 中的常数未优化。
- **条件性**：位界依赖 Renegar 型实代数判定后端，后端本身的实现与常数不在本条范围内。
- **不是 FPT**：指数依赖 $q$，不能读成关于 $q$ 的 FPT；与 03.03.01 的 $\ell$-FPT 界不可互相推出。

## 验收标准

- `lake build Q1.Section03_ParametricComplexity.Subsection02_FixedOrder.R03_02_01_FixedOrder.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 从已有声明接续

为选定枢轴的坐标矩阵编码自由列和单位列；从非零子式构造图卡见证，反向读出可行子空间。把 chart_count_le_pow 与每支实代数判定代价相乘，然后替换 β 为输入长度上界。

- 定理 1 的整体复杂度界（依赖 03.01.01 的 β 与 02.04.01 的 chart 数据）
