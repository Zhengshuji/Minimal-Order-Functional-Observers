# TODO：03.01.04 固定参数 Grassmann 图表的系数位长界

纸面完整；Lean 已有展开接口与常数。缺口：

- chart 的 Cramer 核基、选行补基与枢轴坐标限制的装配；
- 把 `prescribed_pair_numerator_bitLen_le`、`candidate_pair_numerator_bitLen_le` 接到实际 `E_0,E_Q`；
- `β_Ψ ≤ 56n³L` 的端到端接口（目前是 `grassmannBeta_of_expansion` 与 `explicit_chart_constants`）。

注意：`ExpansionBounds`、`BetaWitness` 等基础接口在 02.04.02 与 03.01.02。
