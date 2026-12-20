# TODO：03.03.04 Grassmann 坐标卡系统的系数位长界

纸面完整；Lean 已有展开接口与常数。缺口：

- chart 的 Cramer 核基、选行补基与枢轴坐标限制的装配；
- 把 `prescribed_pair_numerator_bitLen_le`、`candidate_pair_numerator_bitLen_le` 接到实际 `E_0,E_Q`；
- `β_Ψ ≤ 56n³L` 的端到端接口（目前是 `grassmannBeta_of_expansion` 与 `explicit_chart_constants`）。

注意：`ExpansionBounds`、`BetaWitness` 等基础接口在 03.01.07 与旧 02.04.02；位长复杂度的进一步装配按当前阶段暂缓。
