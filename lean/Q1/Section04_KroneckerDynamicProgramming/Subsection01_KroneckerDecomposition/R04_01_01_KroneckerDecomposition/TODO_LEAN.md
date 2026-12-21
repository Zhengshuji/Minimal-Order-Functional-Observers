# TODO_LEAN：04.01.01 Kronecker 分解与右块提取

- 状态：**partial**；可观测链、右块计数、标准右块投影、多块模型汇总（`b`、`a_Σ`、`m_a`）、`kappa` 与观测滤过增量接口已迁入并构建。
- 未完成：
  1. 一般矩阵束到右块直和（若干个 `L_a`）的完整几何等价；
  2. 由该几何分解把实际的 `b`、`a_Σ`、`m_a` 接到 `BlockSummary.lean` 的多块模型；
  3. 由一般分解下的块重数完整推出 Proposition 3.6 的全部恒等式，而不只是在矩阵模型与多块模型中分别给出对应接口。
- 需要帮助：提供一般矩阵束的标准形/Kronecker 严格等价接口，并把其列空间模型识别为 `sumChain` 型直和。
- 验收：`lake build Q1.Section04_KroneckerDynamicProgramming.Main` 通过，且 04.01.01 文档 §5 的跨条目几何缺口关闭。
