# TODO_LEAN：04.04.03 行槽模型的最小阶与恢复

- 状态：**partial**；旧 06.03.01 的 `ReachableDimension`、行槽阶数界、`slotMinimum` 与截断接口已迁入；已构建验证。
- 未完成：
  1. **hDims 几何桥**：证明 DP 的 `allDimensions` 恰为原始实例的实际可达维数集合；
  2. 超平面限缩 `hyperplaneLimitation` 与映射矩阵/零化子构造尚未形式化；
  3. 从 DP 回溯分裂型到矩阵 `R` 的端到端可计算恢复尚未接入。
- 需要帮助：实际几何到 `ReachableDimension` 的双向桥，以及把 04.03/04.04 的选列、限缩和零化子证明接到 `slotMinimum`。
- 验收：`lake build ...R04_04_03_RowSlotOrder.Main` 通过，且 hDims 与恢复接口不带条件性假设。
