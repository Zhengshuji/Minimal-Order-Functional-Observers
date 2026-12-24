# 02.01.01 · LeanArchitect

[数学蓝图](../blueprint-my/Compression.md) · [陈述与证明依赖](compression.graph.md) · [逐项审计](../Q1/Audit/Compression.lean)

每个节点对应 Lean 声明上的蓝图注解。定理另有独立的命题规格。

<a id="result-01-01-01"></a>

## 01.01.01

<a id="def.rowSpace"></a>

### §3.1 行空间

[`Q1.LinearAlgebra.RowCore.rowSpace`](../Q1/LinearAlgebra/RowCore/Definitions.lean#L10)

域 $K$ 上，$\operatorname{row}M$ 为所有行在 $K^n$ 中张成的子空间。

<a id="result-02-01-01"></a>

## 02.01.01

<a id="compression.stack"></a>

### §3.1 秩恒等式

[`Q1.LinearAlgebra.Compression.rank_fromRows_eq_rank_add_rank_mul`](../Q1/LinearAlgebra/Compression/Proofs/Stack.lean#L12) · [命题](../Q1/LinearAlgebra/Compression/Statements.lean#L20)

对任意域上同宽矩阵 $P,M$，若 $N$ 的列张成 $\ker P$，则 $\operatorname{rank}[P;M]=\operatorname{rank}P+\operatorname{rank}(MN)$；不要求 $N$ 的列线性无关。

**证明思路**　先用堆叠映射的核的核–零度公式得到中间形式，再把 $M$ 在 $\ker P$ 上的像识别为 $(MN)$ 的像。

<a id="def.kernelBasisMatrix"></a>

### §3.2 核空间

[`Q1.LinearAlgebra.Compression.kernelBasisMatrix`](../Q1/LinearAlgebra/Compression/Definitions.lean#L77)

对矩阵 $P$，`kernelBasisMatrix P` 的列由 $\ker P$ 的一组基按坐标排成，列指标取该核的有限维数。

<a id="def.CompressionData"></a>

### §3.3 压缩数据

[`Q1.LinearAlgebra.Compression.CompressionData`](../Q1/LinearAlgebra/Compression/Definitions.lean#L44)

记录压缩块 $H,H_A$、$\omega=\operatorname{rank}H$ 以及该等式。

<a id="def.compressionOf"></a>

### §3.3 压缩数据构造

[`Q1.LinearAlgebra.Compression.compressionOf`](../Q1/LinearAlgebra/Compression/Definitions.lean#L55)

由 $L,A,N$ 取 $H=LN$、$H_A=LAN$、$\omega=\operatorname{rank}H$。

<a id="def.pencil"></a>

### §3.3 矩阵束

[`Q1.LinearAlgebra.Compression.pencil`](../Q1/LinearAlgebra/Compression/Definitions.lean#L36)

给定同阶矩阵 $H,H_A$ 与频率 $\lambda$，定义 $P(\lambda)=\lambda H-H_A$。

<a id="compression.algebraic"></a>

### §3.4 行空间形式

[`Q1.LinearAlgebra.Compression.rawAlgebraic_iff_rowSpace`](../Q1/LinearAlgebra/Compression/Proofs/Algebraic.lean#L107) · [命题](../Q1/LinearAlgebra/Compression/Statements.lean#L31)

若 $N$ 的列张成 $\ker[CA;C]$，则 $(5a)$ 等价于 $\operatorname{row}H_A\subseteq\operatorname{row}H$，其中 $H=LN,\ H_A=LAN$。

**证明思路**　对 $[LA;L;CA;C]$ 与 $[L;CA;C]$ 分别应用秩恒等式消去公共块 $CA,C$。

<a id="compression.factor"></a>

### §3.5 因子化

[`Q1.LinearAlgebra.Compression.rawAlgebraic_iff_exists_factor`](../Q1/LinearAlgebra/Compression/Proofs/Algebraic.lean#L120) · [命题](../Q1/LinearAlgebra/Compression/Statements.lean#L41)

在 $(5a)$ 的行空间形式下，$(5a)$ 等价于存在 $q\times q$ 矩阵 $F$ 使 $H_A=FH$。

**证明思路**　正向逐行取 $H_A$ 行的线性组合系数；反向由乘积的行空间包含直接得到。

<a id="compression.spectral"></a>

### §3.6 逐点秩形式

[`Q1.LinearAlgebra.Compression.rawSpectral_iff_pointwiseRank`](../Q1/LinearAlgebra/Compression/Proofs/Spectral.lean#L58) · [命题](../Q1/LinearAlgebra/Compression/Statements.lean#L51)

若 $N$ 的列张成 $\ker[CA;C]$，则 $(5b)$ 等价于：对每个 $\lambda\in\mathbb C$，$\operatorname{rank}(\lambda H-H_A)=\operatorname{rank}H$。

**证明思路**　逐频率对 $[\lambda L-LA;CA;C]$ 与 $[L;CA;C]$ 应用秩恒等式，消去公共块并化简 $(\lambda L-LA)N$。

<a id="compression.zero"></a>

### §3.7 秩相等

[`Q1.LinearAlgebra.Compression.rank_HA_eq_rank_H_of_rawSpectral`](../Q1/LinearAlgebra/Compression/Proofs/Spectral.lean#L72) · [命题](../Q1/LinearAlgebra/Compression/Statements.lean#L61)

若 $(5b)$ 成立，则 $\operatorname{rank}H_A=\operatorname{rank}H$。

**证明思路**　在逐点秩条件中取 $\lambda=0$，并使用取负不改变秩。

<a id="def.pairMatrix"></a>

### §3.8 行对矩阵

[`Q1.LinearAlgebra.Compression.pairMatrix`](../Q1/LinearAlgebra/Compression/Definitions.lean#L68)

定义 $M_{\mathrm{pair}}=[N,AN]$。

<a id="compression.inverse"></a>

### §3.9 内逆恢复

[`Q1.LinearAlgebra.Compression.generalizedInverse_lift`](../Q1/LinearAlgebra/Compression/Proofs/Inverse.lean#L13) · [命题](../Q1/LinearAlgebra/Compression/Statements.lean#L87)

若 $B$ 的内逆 $G$ 满足 $BGB=B$，且 $Y$ 的行空间包含于 $B$ 的行空间，则 $(YG)B=Y$。

**证明思路**　把 $Y$ 写成 $XB$，再用结合律与 $BGB=B$ 化简。

<a id="compression.lift"></a>

### §3.9 提升

[`Q1.LinearAlgebra.Compression.lift_iff_rowSpace_pair`](../Q1/LinearAlgebra/Compression/Proofs/Lifting.lean#L14) · [命题](../Q1/LinearAlgebra/Compression/Statements.lean#L73)

前 $r_0$ 行已由 $L_0$ 固定时，存在自由行块 $R$ 使 $H=LN,\ H_A=LAN$，当且仅当 $\operatorname{row}[H_f,H_{A,f}]\subseteq\operatorname{row}[N,AN]$。

**证明思路**　正向由 $[H_f,H_{A,f}]=R[N,AN]$；反向对行空间包含的每一行取左乘因子，合并成 $R$，固定行由前 $r_0$ 行条件给出。
