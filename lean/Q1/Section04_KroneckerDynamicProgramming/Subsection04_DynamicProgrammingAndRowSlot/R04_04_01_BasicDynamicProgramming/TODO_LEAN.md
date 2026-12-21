# TODO_LEAN：04.04.01 基础动态规划

- 状态：**partial**；旧 06.02.03 的基础状态、转移、基础表与读回接口已迁入；已构建验证。
- 未完成：
  1. 把抽象前缀判据接到实际几何前缀轮廓（04.03.05 及上游右块/允许空间数据）；
  2. 接入原始评价矩阵的 Smith 形与最大子式 gcd，证明饱和像和无穷远截断的数值输入等式；
  3. 对实际实例验证基础 DP 表的 soundness/completeness。
- 需要帮助：提供实际前缀轮廓到 `prefixCheck c g d` 三个函数的逐点等式，以及从几何数据到 `splittingConfig` 的实例化接口。
- 验收：`lake build ...R04_04_01_BasicDynamicProgramming.Main` 通过，且 `table_sound`、`table_complete` 等用于实际实例。
