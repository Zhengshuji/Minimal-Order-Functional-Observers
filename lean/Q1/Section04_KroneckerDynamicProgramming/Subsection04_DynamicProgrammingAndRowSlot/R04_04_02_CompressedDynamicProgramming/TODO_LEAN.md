# TODO_LEAN：04.04.02 压缩动态规划

- 状态：**partial**；旧 06.02.03 的支配引理、压缩前沿、压缩表和 `allDimensions` 已迁入；已构建验证。
- 未完成：
  1. 与真实几何前缀轮廓对接（与 04.04.01 共用缺失桥）；
  2. 回溯表项的进一步接口（压缩表规模界已由 `TableSize.lean` 补齐）。
- 需要帮助：提供实际 `Config` 的 `prefixOK` 实例化，以及压缩表在真实输入上的 `allDimensions` 等式。
- 验收：`lake build ...R04_04_02_CompressedDynamicProgramming.Main` 通过，且 `tableMax_*`、`mem_allDimensions_iff` 接入实际实例。
