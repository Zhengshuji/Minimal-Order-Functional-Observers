# 02.01.01 压缩判据蓝图

[正文 02.01.01](../docs/成果/02_等价变形及系统结构研究/02.01_原问题的等价变形/02.01.01_压缩判据（含秩恒等式）.md) · [声明与源码](../generated/compression.md) · [实施计划](../management/Plan.md)

本页是 02.01.01 的数学规格与 Lean 声明对照。正文的压缩数据按 $\mathbb C$ 陈述；
§3.1 的秩恒等式在一般域上单独给出。各行首列是稳定 ID，依赖用逗号分隔并排在使用者之前。
定义入口不计为证明目标。该组通过 `Q1.Compression.Statements` 与 `Q1.Compression.Main`
独立构建，不导入旧章节目录。

## 核对记录

§3.1 只假定列空间等于核，不能擅自加上 §3.2 的列满秩要求。Lean 陈述
`compression.stack` 只要求 `N` 的列张成 `ker P`；复域压缩判据的陈述对 `N` 也只要求
这一条件，因而比正文“取一组基”的特例更强。分别检验了 $P$ 零核、$M$ 空行与 $P=0$：
公式在对应退化情形仍成立（$P=0$ 时 $N$ 满射，$M$ 空行时 $MN$ 为空矩阵）。
§3.1 的原始假设不需要额外改动。

<a id="compression.data"></a>

## 数据定义

稳定 ID `compression.data` 对应 §3.2–3.3 的核空间基、两块压缩数据与矩阵束，
以及 §3.8 的行对矩阵。定义入口：

定义入口 Q1.LinearAlgebra.Compression.Definitions

`CompressionData` 记录 `H, H_A, ω` 与 `ω = rank H`；`compressionOf` 由 `L, A, N`
给出 `H = L N`、`H_A = L A N`；`pencil` 是 $P(\lambda)=\lambda H-H_A$；
`pairMatrix` 是 $[N,\ AN]$。核空间基矩阵 `kernelBasisMatrix` 由 `Module.finBasis`
构造，其列张成核且列线性无关；构造与性质在
`Q1.LinearAlgebra.Compression.Internal.Data` 中验证，不作为公开验收目标。

行堆叠采用 $[CA;\ C]$；它与正文的 $[C;\ CA]$ 只差行置换，核与秩相同。
$(5a)$、$(5b)$ 的原始与压缩形式定义沿用共享库
`Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion.Definitions`。

## 目标

- @compression.stack Q1.LinearAlgebra.Compression.rank_fromRows_eq_rank_add_rank_mul - §3.1 一般域秩恒等式 $\operatorname{rank}[P;M]=\operatorname{rank}P+\operatorname{rank}(MN_P)$
- @compression.algebraic Q1.LinearAlgebra.Compression.rawAlgebraic_iff_rowSpace compression.stack §3.4 $(5a)$ 的行空间形式
- @compression.factor Q1.LinearAlgebra.Compression.rawAlgebraic_iff_exists_factor compression.algebraic §3.5 同一方阵的因子化形式
- @compression.spectral Q1.LinearAlgebra.Compression.rawSpectral_iff_pointwiseRank compression.stack §3.6 $(5b)$ 的逐点秩形式
- @compression.zero Q1.LinearAlgebra.Compression.rank_HA_eq_rank_H_of_rawSpectral compression.spectral §3.7 取零频率得秩相等
- @compression.lift Q1.LinearAlgebra.Compression.lift_iff_rowSpace_pair - §3.8–3.9 固定行相容时的自由行提升
- @compression.inverse Q1.LinearAlgebra.Compression.generalizedInverse_lift - §3.9 任一内逆给出的恢复公式

## 底域与量词

- `compression.stack`：一般域；`N` 的列指标可为空，`N` 的列无需线性无关。
- `compression.algebraic`、`factor`、`spectral`、`zero`、`lift`：$\mathbb C$；量词逐条写在
  `Q1.LinearAlgebra.Compression.Statements` 的独立命题中。`lift` 中的自由行数可以为
  $0$。
- `compression.inverse`：一般域。陈述只假设给定内逆 `B G B = B`，不主张无条件存在性；
  存在性由 `Q1.LinearAlgebra.Compression.Internal.GeneralizedInverse` 的支撑引理给出。

## 复核说明

- `rawAlgebraic_iff_exists_factor` 的证明同时引入 `pencil_eq_of_factor`
  （同一证明模块），由 `H_A = F H` 直接推出
  $P(\lambda)=(\lambda I-F)H$；该矩阵束分解是因子化的计算推论，不单列公开目标。
- `lift_iff_rowSpace_pair` 用行空间因子化得到存在方向；`generalizedInverse_lift`
  在给定内逆 `B G B = B` 时推出 `(Y G) B = Y`。内逆存在性由
  `Q1.LinearAlgebra.Compression.Internal.GeneralizedInverse` 证明并随
  `Q1.Compression.Main` 构建，不主张正文未给出的额外条件。
- 证明只引入共享线性代数库与本页登记的模块；`Q1.Compression.Main` 的闭包不含
  `Q1.Section02_EquivalentReformulation`。

## 语义警示与未决项

- §4.1 使用配对 $xy$，不能不加说明地换成带共轭的内积；证明用零化子包含和维数处理。
- $Y=0$ 时对所有 $G$ 都有 $YG=0$，内逆不同不保证输出不同。若要证明有实例能产生两个
  不同提升，需要给出同一输入、两个内逆和输出不等的证据。
- 复矩阵提升只给出复解。回到 Section 01 的实矩阵设计，必须补实性条件或证明实解恢复；
  本组不作为已证结论。
- §3.10 的稳定 ID `compression.distinct` 尚未接入验收。需要分开处理保持秩判据、
  存在不同输出和实设计可恢复性，分别确定量词；本节不把它并入上述七个目标。
