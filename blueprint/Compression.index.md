# Compression 声明绑定

[数学推导](Compression.md) · [全节](Section02.md)

<a id="compression.data"></a>

定义入口 Q1.LinearAlgebra.Compression.Definitions

- @compression.stack Q1.LinearAlgebra.Compression.rank_fromRows_eq_rank_add_rank_mul - §3.1 一般域秩恒等式 $\operatorname{rank}[P;M]=\operatorname{rank}P+\operatorname{rank}(MN_P)$
- @compression.algebraic Q1.LinearAlgebra.Compression.rawAlgebraic_iff_rowSpace compression.stack §3.4 $(5a)$ 的行空间形式
- @compression.factor Q1.LinearAlgebra.Compression.rawAlgebraic_iff_exists_factor compression.algebraic §3.5 同一方阵的因子化形式
- @compression.spectral Q1.LinearAlgebra.Compression.rawSpectral_iff_pointwiseRank compression.stack §3.6 $(5b)$ 的逐点秩形式
- @compression.zero Q1.LinearAlgebra.Compression.rank_HA_eq_rank_H_of_rawSpectral compression.spectral §3.7 取零频率得秩相等
- @compression.lift Q1.LinearAlgebra.Compression.lift_iff_rowSpace_pair - §3.8–3.9 固定行相容时的自由行提升
- @compression.inverse Q1.LinearAlgebra.Compression.generalizedInverse_lift - §3.9 任一内逆给出的恢复公式
