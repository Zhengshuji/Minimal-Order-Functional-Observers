# TODO_LEAN：03.02.01 固定阶判定与多项式时间上界

- 当前状态：**partial**

## 已验证

`exists_pivot_factorization` 给出基列、坐标矩阵唯一性和单位主元。`chartRows_iff_exists_rows` 验证固定块与自由行约束对应同一个观测器见证。`exists_rat_rowPair_annihilator` 验证有理湮灭矩阵可直接扩张到实数后使用。

`chartRankTest_iff_exists_coordinates` 把单位主元、固定行和自由行对约束统一为一个增广秩测试。`exists_rank_test_chart_iff` 接入实矩阵、全复频率的 Gram 方程，给出正秩分支的代数充要性。`exists_zero_compressed_pair_iff` 处理两块均为零的分支。`fixed_order_charts_iff` 合并零秩与正秩，给出固定阶压缩判定的完整代数等价。

## 待补

1. 从 02.04.01 有理基和 03.01.01 的高度界实例化实际图卡系数。给出计算有理湮灭矩阵的过程和代价。
2. 按增广秩一致性展开联合系统，明确秩分支、变量数、次数和系数界。所有固定行与自由行等式须约束同一个坐标矩阵。
3. 接原始合法阶数窗口及 Renegar 型后端的输入成本，证明完整位复杂度。

验收运行 `lake build Q1.All`、成果映射、依赖闭包和公理检查。
