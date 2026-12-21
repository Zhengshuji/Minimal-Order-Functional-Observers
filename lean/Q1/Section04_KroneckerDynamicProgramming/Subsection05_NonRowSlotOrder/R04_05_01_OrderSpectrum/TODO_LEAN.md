# TODO_LEAN：04.05.01 非行槽阶数约定的阶谱

- 状态：**partial**；旧 06.03.02 的三约定接口已迁入；`Spectrum.lean` 已形式化有限区间并、分量长度、无空档和精确缺失阶，`SpectrumAccept.lean` 已接通 `acceptsDimension`；已构建验证。
- 未完成：
  1. hDims 几何桥：原始实例的 DP 可达维数表与实际可达维数一致；
  2. 原始问题可行集 \(\mathcal F_q^{\mathrm{full}}\)、\(\mathcal F_q^{\mathrm{io}}\) 与上述区间并阶谱之间的实际矩阵桥尚未形式化；
  3. 阶谱集合与 `hDims` 的参数化对接尚未完成，因此 Result 仍为 partial。
- 需要帮助：将 04.04.03 的实际 `ReachableDimension` 与 DP `allDimensions` 的等式接入 `mem_fullOrderSpectrum_iff_acceptsDimension`。
- 验收：`lake build ...R04_05_01_OrderSpectrum.Main` 通过，且 `hDims` 前提被实际实例证明。
