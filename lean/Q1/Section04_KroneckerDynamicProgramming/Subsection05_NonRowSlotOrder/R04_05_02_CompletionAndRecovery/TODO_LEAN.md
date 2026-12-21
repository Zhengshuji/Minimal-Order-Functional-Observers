# TODO_LEAN：04.05.02 非行槽约定的补行与恢复

- 状态：**partial**；`claim5_exists_rows` 已迁入；`Completion.lean` 已对任意给定可行 `W` 形式化 `exists_fullRank_rows`、`exists_outputIndependent_rows` 与 `exists_outputIndependent_rows_rank`；已构建验证。
- 未完成：
  1. 从 DP 回溯分裂型构造可达空间 `W`（依赖 04.04.03 的恢复链与 04.03.03 的前缀判据）；
  2. 不可行性已由 `Infeasibility.lean` 在 hDims 前提下形式化；hDims 本身及原始实例桥仍需证明。
- 需要帮助：把 `allDimensions` 中的每个 `w` 对应到实际可行 `W`，并把 `exists_fullRank_rows`/`exists_outputIndependent_rows` 的假设改写成原始实例的区间条件。
- 验收：`lake build ...R04_05_02_CompletionAndRecovery.Main` 通过，且补行定理不再以外部给定 `W` 为前提。
