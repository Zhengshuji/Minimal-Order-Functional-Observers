# TODO_LEAN：04.04.05 行槽模型主定理

- 状态：**partial**；旧 06.03.04 的截断、扫描、lifter 规格、经典求解器与 `SlotCandidate` 接口已迁入；已构建验证。
- 未完成：
  1. 可计算 lifter：从 DP/回溯次数列生成矩阵见证，替换经典选择；
  2. 位成本与 FIND 输出位长；
  3. 实际可达维数表，以及 04.04.03 的限缩/恢复链接入。
- 需要帮助：可计算的回溯/补基接口，以及 04.04.04 的逐阶段成本证书。FIND 是文档要求，不能降级为只做 DEC/扫描。
- 验收：`lake build ...R04_04_05_RowSlotMainTheorem.Main` 通过，且 `slotScanSolver_spec` 等不再依赖经典存在性 lifter。
