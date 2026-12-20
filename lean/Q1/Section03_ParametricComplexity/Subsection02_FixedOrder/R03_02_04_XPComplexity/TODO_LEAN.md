# TODO_LEAN：03.02.04 固定阶判定的 XP 复杂度

- 状态：**partial**
- 已迁入：`ChartCount`、`ChartEntries`、`ChartIndexCard`、`ChartPolynomial`（来自原 03.02.01 的复杂度层）。
- 已形式化：图卡计数、指数复合、块变量/图卡变量基数、方程索引基数与 chart polynomial 次数等。
- 未完成：整体位复杂度与 XP 时间上界；实际有理零空间基到零化子 `D` 的构造与位长账本（当前阶段暂缓）；`ChartEntries` 与整体判定系统的接线。
- 相关旧说明：需要从 `exists_chart_data_bounded` 的补基/kernel 输出构造整数 `D`，再与 `chartLhs_D_single`、`fixed_order_charts_iff` 接合。位长部分与 03.01.07/03.01.08 的显式界暂缓。
- 文档：`docs/成果/03_参数化与复杂度/03.02_q参数化方法/03.02.04_固定阶判定的XP复杂度.md`
