# 02.01.01 · 从数学规格到证明

[蓝图](../blueprint/Compression.md) · [类型与公理检查](../lean/Q1/Audit/Compression.lean)

下表只记录映射。编译和公理检查由独立构建执行。

<a id="compression.data"></a>

[定义](../lean/Q1/LinearAlgebra/Compression/Definitions.lean)

- <a id="compression.stack"></a>§3.1 一般域秩恒等式 $\operatorname{rank}[P;M]=\operatorname{rank}P+\operatorname{rank}(MN_P)$ · [命题](../lean/Q1/LinearAlgebra/Compression/Statements.lean#L22) · [证明](../lean/Q1/LinearAlgebra/Compression/Proofs/Stack.lean#L11) · `rank_fromRows_eq_rank_add_rank_mul`
- <a id="compression.algebraic"></a>§3.4 $(5a)$ 的行空间形式 · [命题](../lean/Q1/LinearAlgebra/Compression/Statements.lean#L34) · [证明](../lean/Q1/LinearAlgebra/Compression/Proofs/Algebraic.lean#L13) · `rawAlgebraic_iff_rowSpace` · 依赖 [compression.stack](#compression.stack)
- <a id="compression.factor"></a>§3.5 同一方阵的因子化形式 · [命题](../lean/Q1/LinearAlgebra/Compression/Statements.lean#L45) · [证明](../lean/Q1/LinearAlgebra/Compression/Proofs/Algebraic.lean#L24) · `rawAlgebraic_iff_exists_factor` · 依赖 [compression.algebraic](#compression.algebraic)
- <a id="compression.spectral"></a>§3.6 $(5b)$ 的逐点秩形式 · [命题](../lean/Q1/LinearAlgebra/Compression/Statements.lean#L56) · [证明](../lean/Q1/LinearAlgebra/Compression/Proofs/Spectral.lean#L12) · `rawSpectral_iff_pointwiseRank` · 依赖 [compression.stack](#compression.stack)
- <a id="compression.zero"></a>§3.7 取零频率得秩相等 · [命题](../lean/Q1/LinearAlgebra/Compression/Statements.lean#L66) · [证明](../lean/Q1/LinearAlgebra/Compression/Proofs/Spectral.lean#L26) · `rank_HA_eq_rank_H_of_rawSpectral` · 依赖 [compression.spectral](#compression.spectral)
- <a id="compression.lift"></a>§3.8–3.9 固定行相容时的自由行提升 · [命题](../lean/Q1/LinearAlgebra/Compression/Statements.lean#L79) · [证明](../lean/Q1/LinearAlgebra/Compression/Proofs/Lifting.lean#L13) · `lift_iff_rowSpace_pair`
- <a id="compression.inverse"></a>§3.9 任一内逆给出的恢复公式 · [命题](../lean/Q1/LinearAlgebra/Compression/Statements.lean#L94) · [证明](../lean/Q1/LinearAlgebra/Compression/Proofs/Inverse.lean#L12) · `generalizedInverse_lift`
