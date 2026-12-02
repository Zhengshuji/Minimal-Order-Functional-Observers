# Section06_Kronecker Kronecker 结构约化

Section 06 汇总：Kronecker 结构约化、组合判据与动态规划，以及行槽模型与复杂度。

| Subsection | 主题 | Result |
|---|---|---|
| Subsection01_GeometricReduction | 几何约化 | 06.01.01、06.01.02 |
| Subsection02_Combinatorics | 组合判据与动态规划 | 06.02.01、06.02.02、06.02.03 |
| Subsection03_RowSlotComplexity | 行槽模型与复杂度 | 06.03.01、06.03.02、06.03.03、06.03.04 |

- Section Tools：暂无
- Lean 入口：`lean/Q1/Section06_Kronecker/Main.lean`

## 主要内容

Section 06 把观测器问题约化到 Kronecker 图卡。06.01 给出原始压缩与右块提取、子丛表示与维数公式。06.02 给出固定分裂型的选列判据、前缀判据，以及动态规划与压缩算法。06.03 给出行槽模型的最小阶、三种阶数约定、位复杂度账本与主定理的复杂度状态。

## 符号约定（本 Section 内统一）

| 符号 | 含义 | 定义处 |
|---|---|---|
| $(H,H_A)$ | 压缩块 | 06.01.01 |
| $Z_I(\Theta)$ | Kronecker 图卡 | 06.01.02 |
| $J$ | 选列指标集 | 06.02.01 |
| 前缀 | 以列前缀判定可行 | 06.02.02 |
| 行槽 | 行槽模型的表示 | 06.03.01 |
| DP | 动态规划/压缩算法 | 06.02.03 |

## Subsection 摘要

- **Subsection01_GeometricReduction**（几何约化）：从原始铅笔压缩出右块，给出子丛表示与维数公式。
- **Subsection02_Combinatorics**（组合判据与动态规划）：固定分裂型下的选列判据与前缀判据，以及动态规划压缩。
- **Subsection03_RowSlotComplexity**（行槽模型与复杂度）：行槽模型的最小阶、三种阶数约定、位复杂度账本与主定理状态。

## 与其他 Section 的关系

| 方向 | 关系 |
|---|---|
| 前驱 | Section00（压缩与结构界）、Section02（谱条件） |
| 后继 | 无（Paper V 侧结论） |
| 被依赖的接口 | `chart_count_le`、`PivotChartData`、`PivotFactorization` |
