# Section 02 · LeanArchitect

[数学蓝图](../blueprint-my/Section02.md) · [陈述与证明依赖](section02.graph.md) · [逐项审计](../Q1/Audit/Section02.lean)

每个节点对应 Lean 声明上的蓝图注解。定理另有独立的命题规格。

<a id="result-02-01-01"></a>

## 02.01.01

<a id="compression.stack"></a>

### §3.1 秩恒等式

[`Q1.LinearAlgebra.Compression.rank_fromRows_eq_rank_add_rank_mul`](../Q1/LinearAlgebra/Compression/Proofs/Stack.lean#L12) · [命题](../Q1/LinearAlgebra/Compression/Statements.lean#L20)

对任意域上同宽矩阵 $P,M$，若 $N$ 的列张成 $\ker P$，则 $\operatorname{rank}[P;M]=\operatorname{rank}P+\operatorname{rank}(MN)$；不要求 $N$ 的列线性无关。

**证明思路**　先用堆叠映射的核的核–零度公式得到中间形式，再把 $M$ 在 $\ker P$ 上的像识别为 $(MN)$ 的像。

<a id="def.kernelBasisMatrix"></a>

### §3.2 核空间

[`Q1.LinearAlgebra.Compression.kernelBasisMatrix`](../Q1/LinearAlgebra/Compression/Definitions.lean#L82)

对矩阵 $P$，该矩阵的列由 $\ker P$ 的一组基按坐标排成，列指标取该核的有限维数。

<a id="def.CompressionData"></a>

### §3.3 压缩数据

[`Q1.LinearAlgebra.Compression.CompressionData`](../Q1/LinearAlgebra/Compression/Definitions.lean#L49)

记录压缩块 $H,H_A$、$\omega=\operatorname{rank}H$ 以及该等式。

<a id="def.compressionOf"></a>

### §3.3 压缩数据构造

[`Q1.LinearAlgebra.Compression.compressionOf`](../Q1/LinearAlgebra/Compression/Definitions.lean#L60)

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

[`Q1.LinearAlgebra.Compression.pairMatrix`](../Q1/LinearAlgebra/Compression/Definitions.lean#L73)

定义 $M_{\mathrm{pair}}=[N,AN]$。

<a id="compression.inverse"></a>

### §3.9 内逆恢复

[`Q1.LinearAlgebra.Compression.generalizedInverse_lift`](../Q1/LinearAlgebra/Compression/Proofs/Inverse.lean#L13) · [命题](../Q1/LinearAlgebra/Compression/Statements.lean#L98)

若 $B$ 的内逆 $G$ 满足 $BGB=B$，且 $Y$ 的行空间包含于 $B$ 的行空间，则 $(YG)B=Y$。

**证明思路**　把 $Y$ 写成 $XB$，再用结合律与 $BGB=B$ 化简。

<a id="compression.lift"></a>

### §3.9 提升

[`Q1.LinearAlgebra.Compression.lift_iff_rowSpace_pair`](../Q1/LinearAlgebra/Compression/Proofs/Lifting.lean#L14) · [命题](../Q1/LinearAlgebra/Compression/Statements.lean#L73)

前 $r_0$ 行已由 $L_0$ 固定时，存在自由行块 $R$ 使 $H=LN,\ H_A=LAN$，当且仅当 $\operatorname{row}[H_f,H_{A,f}]\subseteq\operatorname{row}[N,AN]$。

**证明思路**　正向由 $[H_f,H_{A,f}]=R[N,AN]$；反向对行空间包含的每一行取左乘因子，合并成 $R$，固定行由前 $r_0$ 行条件给出。

<a id="compression.nonunique"></a>

### §3.10 提升的非唯一性

[`Q1.LinearAlgebra.Compression.lift_nonunique`](../Q1/LinearAlgebra/Compression/Proofs/Nonunique.lean#L13) · [命题](../Q1/LinearAlgebra/Compression/Statements.lean#L87)

存在矩阵 $B,Y$ 与两个不同的内逆 $G_1,G_2$，使 $Y$ 的行空间包含于 $B$ 的行空间，两组恢复公式都成立，但 $YG_1\ne YG_2$。

**证明思路**　取 $B=\operatorname{diag}(1,0)$、$Y=[1,0]$；两个内逆在右上角分别取 $0$ 与 $1$，其余位置按内逆条件取相同值即可。

<a id="result-02-01-02"></a>

## 02.01.02

<a id="def.pairRowMap"></a>

### §3.1 行对映射

[`Q1.LinearAlgebra.RowPair.pairRowMap`](../Q1/LinearAlgebra/RowPair/Definitions.lean#L18)

定义线性映射 $\rho(u)=(uN,uAN)$。

<a id="def.compressedPairSpace"></a>

### §3.2 压缩行对空间

[`Q1.LinearAlgebra.RowPair.compressedPairSpace`](../Q1/LinearAlgebra/RowPair/Definitions.lean#L82)

定义 $W=\operatorname{row}(\rho(L))=\operatorname{row}[LN,LAN]$。

<a id="def.pairRowSpace"></a>

### §3.2 行对子空间

[`Q1.LinearAlgebra.RowPair.pairRowSpace`](../Q1/LinearAlgebra/RowPair/Definitions.lean#L28)

定义 $\mathcal T_{\mathrm{pair}}$ 为行对 $(H,H_A)$ 的各行所张成的子空间。

<a id="def.pairSpace"></a>

### §3.2 行对空间

[`Q1.LinearAlgebra.RowPair.pairSpace`](../Q1/LinearAlgebra/RowPair/Definitions.lean#L37)

定义 $\mathcal T_{\mathrm{pair}}=\operatorname{row}[N,AN]$。

<a id="def.pi1"></a>

### §3.3 第一投影

[`Q1.LinearAlgebra.RowPair.pi1`](../Q1/LinearAlgebra/RowPair/Definitions.lean#L46)

对行对空间 $W$，定义 $\pi_1(W)$ 为 $(h,g)\mapsto h$ 的像。

<a id="def.pi2"></a>

### §3.3 第二投影

[`Q1.LinearAlgebra.RowPair.pi2`](../Q1/LinearAlgebra/RowPair/Definitions.lean#L55)

对行对空间 $W$，定义 $\pi_2(W)$ 为 $(h,g)\mapsto g$ 的像。

<a id="def.piInf"></a>

### §3.3 无穷远投影

[`Q1.LinearAlgebra.RowPair.piInf`](../Q1/LinearAlgebra/RowPair/Definitions.lean#L73)

约定 $\pi_\infty=\pi_1$。

<a id="def.piLam"></a>

### §3.3 频率投影

[`Q1.LinearAlgebra.RowPair.piLam`](../Q1/LinearAlgebra/RowPair/Definitions.lean#L64)

对 $(h,g)$ 与 $\lambda$，定义 $\pi_\lambda(W)$ 为 $(h,g)\mapsto\lambda h-g$ 的像。

<a id="def.projectionU"></a>

### §3.4 投影空间

[`Q1.LinearAlgebra.RowPair.projectionU`](../Q1/LinearAlgebra/RowPair/Definitions.lean#L92)

定义 $U=\pi_1(W)$。

<a id="projection.condA"></a>

### §3.5 代数条件的投影形式

[`Q1.LinearAlgebra.RowPair.condA_via_W`](../Q1/LinearAlgebra/RowPair/Proofs/Projections.lean#L16) · [命题](../Q1/LinearAlgebra/RowPair/Statements.lean#L18)

对 $W=\operatorname{row}[H,H_A]$，$(5a)$ 等价于 $\pi_2(W)\subseteq\pi_1(W)$。

**证明思路**　$\pi_1(W)=\operatorname{row}H$、$\pi_2(W)=\operatorname{row}H_A$，再代入压缩判据的行空间形式。

<a id="projection.condB"></a>

### §3.6 谱条件的投影形式

[`Q1.LinearAlgebra.RowPair.condB_via_W`](../Q1/LinearAlgebra/RowPair/Proofs/Projections.lean#L34) · [命题](../Q1/LinearAlgebra/RowPair/Statements.lean#L26)

对 $W=\operatorname{row}[H,H_A]$，$(5b)$ 等价于对每个 $\lambda\in\mathbb C$，$\dim\pi_\lambda(W)=\dim\pi_1(W)$。

**证明思路**　$\pi_\lambda(W)=\operatorname{row}(\lambda H-H_A)$，再代入谱条件的逐点秩形式与行空间维数。

<a id="projection.key"></a>

### §3.7 关键等式

[`Q1.LinearAlgebra.RowPair.pi1_eq_pi2_eq_piLam_iff`](../Q1/LinearAlgebra/RowPair/Proofs/Projections.lean#L63) · [命题](../Q1/LinearAlgebra/RowPair/Statements.lean#L35)

对 $W=\operatorname{row}[H,H_A]$，$(5a)\land(5b)$ 等价于 $\pi_1(W)=\pi_2(W)$ 且对所有 $\lambda$ 有 $\pi_\lambda(W)=\pi_1(W)$。

**证明思路**　取 $\lambda=0$ 由等维得到 $\pi_2=\pi_1$；再由因子化 $H_A=FH$ 得到频像包含关系并合并等维。反向直接由两个投影条件和投影定义读取。

<a id="projection.infinity"></a>

### §3.8 含无穷远投影的等价形式

[`Q1.LinearAlgebra.RowPair.projections_eq_U_iff`](../Q1/LinearAlgebra/RowPair/Proofs/Derived.lean#L13) · [命题](../Q1/LinearAlgebra/RowPair/Statements.lean#L45)

对 $K=[L_0;R]$、$W=\operatorname{row}(\rho(K))$，$(5a)\land(5b)$ 等价于所有有限频率像与 $\pi_\infty$ 都等于 $U$。

**证明思路**　正向由关键等式与 $\pi_\infty=\pi_1$；反向由 $\pi_\infty(W)=U$ 与 $0$ 频率投影 $\pi_0=\pi_2$ 推出 $\pi_1=\pi_2$，再用关键等式。

<a id="result-02-02-01"></a>

## 02.02.01

<a id="def.FullColumnRankReduction"></a>

### §3.1 全列秩约化数据

[`Q1.Observer.Compression.FullColumnRankReduction`](../Q1/Observer/Compression/Definitions.lean#L19)

约化数据由维数 $\omega$、矩阵 $X,B$、等式 $H=XB$、$X$ 的左逆 $X_L$ 与 $B$ 的右逆 $C$ 组成，并带有 $X_LX=1$、$BC=1$。

<a id="coordinate.algebraic"></a>

### §3.2 代数条件的坐标形式

[`Q1.Observer.Compression.exists_factor_iff_exists_factor_mul`](../Q1/Observer/Compression/Proofs/FullColumnRank.lean#L21) · [命题](../Q1/Observer/Compression/Statements.lean#L20)

若 $H=XB$ 且 $X$ 有左逆 $X_L$，则存在 $F$ 使 $H_A=FH$ 当且仅当存在 $G$ 使 $H_A=GB$。

**证明思路**　正向取 $G=FX$；反向取 $F=GX_L$，并用 $X_LX=1$ 消去 $X$。

<a id="coordinate.pencil"></a>

### §3.3 压缩恒等式

[`Q1.Observer.Compression.pencil_eq_mul`](../Q1/Observer/Compression/Proofs/FullColumnRank.lean#L43) · [命题](../Q1/Observer/Compression/Statements.lean#L28)

对任意频率 $\lambda$，若 $G=FX$，则 $P(\lambda)=\lambda(XB)-(FX)B=(\lambda X-FX)B$。

**证明思路**　展开矩阵减法与数乘即可。

<a id="coordinate.pencilQ"></a>

### §3.3 约化束的因子化

[`Q1.Observer.Compression.pencilQ_eq`](../Q1/Observer/Compression/Proofs/FullColumnRank.lean#L56) · [命题](../Q1/Observer/Compression/Statements.lean#L34)

对任意频率 $\lambda$，有 $Q(\lambda)=\lambda X-FX=(\lambda I-F)X$。

**证明思路**　展开矩阵减法与数乘即可。

<a id="coordinate.rankPencil"></a>

### §3.3 压缩束的秩保持

[`Q1.Observer.Compression.rank_pencil_eq_rank_pencilQ`](../Q1/Observer/Compression/Proofs/FullColumnRank.lean#L78) · [命题](../Q1/Observer/Compression/Statements.lean#L40)

若 $B$ 有右逆，则对任意频率 $\lambda$，有 $\operatorname{rank}P(\lambda)=\operatorname{rank}Q(\lambda)$，其中 $P(\lambda)=\lambda XB-(FX)B$、$Q(\lambda)=\lambda X-FX$。

**证明思路**　先写 $P(\lambda)=Q(\lambda)B$，再用有右逆的右乘不改变秩。

<a id="coordinate.spectral"></a>

### §3.4 谱条件的坐标形式

[`Q1.Observer.Compression.spectral_iff_rank_pencilQ`](../Q1/Observer/Compression/Proofs/FullColumnRank.lean#L94) · [命题](../Q1/Observer/Compression/Statements.lean#L48)

若 $B$ 有右逆，则对所有频率 $\lambda$ 有 $\operatorname{rank}P(\lambda)=\omega$，当且仅当对所有频率有 $\operatorname{rank}Q(\lambda)=\omega$。

**证明思路**　逐频率使用 $\operatorname{rank}P(\lambda)=\operatorname{rank}Q(\lambda)$。

<a id="coordinate.recover"></a>

### §3.5 压缩的对偶恢复

[`Q1.Observer.Compression.recover_compressed_from_reduced`](../Q1/Observer/Compression/Proofs/FullColumnRank.lean#L123) · [命题](../Q1/Observer/Compression/Statements.lean#L56)

若 $X$ 有左逆、$B$ 有右逆，且约化束 $Q(\lambda)=\lambda X-G$ 对所有频率满列秩 $\omega$，则取 $H=XB$、$H_A=GB$ 后有 $H_A\in\operatorname{row}H$ 且 $\operatorname{rank}(\lambda H-H_A)=\operatorname{rank}H$。

**证明思路**　代数条件由 $G=(GX_L)X$ 推出；谱条件由 $\operatorname{rank}(QB)=\operatorname{rank}Q$ 与 $Q$ 处处满列秩推出。

<a id="coordinate.recoverRows"></a>

### §3.6 自由行的恢复

[`Q1.Observer.Compression.recover_freeRows_from_reduced`](../Q1/Observer/Compression/Proofs/FullColumnRank.lean#L153) · [命题](../Q1/Observer/Compression/Statements.lean#L79)

设 $X,G$ 按前 $r_0$ 行分块且 $X_L$ 是整体左逆、$B$ 有右逆、整体约化束处处满列秩；若前块满足 $X_0B=L_0N$、$G_0B=L_0AN$，且 $\operatorname{row}[X_fB,\ G_fB]\subseteq\operatorname{row}M_{\mathrm{pair}}$，则对任一内逆 $M^\dagger$，$R=[X_fB,\ G_fB]M^\dagger$ 恢复两块自由行，使 $L=[L_0;R]$ 的压缩数据为 $(H,H_A)$ 并满足 $(5a)(5b)$。

**证明思路**　用 02.01.01 的内逆恢复公式把 $[X_fB,G_fB]$ 写成 $R M_{\mathrm{pair}}$，再逐块比较 $N$ 与 $AN$ 的乘积；最后用 02.02.01 §3.5 把压缩条件提升到 $L$。

<a id="def.recoveredFreeRows"></a>

### §3.6 自由行恢复

[`Q1.Observer.Compression.recoveredFreeRows`](../Q1/Observer/Compression/Definitions.lean#L35)

给定自由行坐标块 $X_f,G_f$、行满秩因子 $B$ 与 $M_{\mathrm{pair}}$ 的内逆 $M^\dagger$，定义 $R=[X_fB,\ G_fB]M^\dagger$。

<a id="coordinate.nonunique"></a>

### §3.7 满行秩因子选择的非唯一性

[`Q1.Observer.Compression.coordinate_nonunique`](../Q1/Observer/Compression/Proofs/FullColumnRank.lean#L232) · [命题](../Q1/Observer/Compression/Statements.lean#L67)

存在约化数据 $(X,G)$、左逆 $X_L$ 与两个不同的满行秩因子 $B_1,B_2$，使两组恢复都满足 $(5a)(5b)$，但 $XB_1\ne XB_2$。

**证明思路**　取 $X=\begin{bmatrix}1\\0\end{bmatrix}$、$G=\begin{bmatrix}0\\1\end{bmatrix}$、$B_1=1$、$B_2=2$；约化束 $Q(\lambda)=[\lambda;-1]$ 有左逆 $[0,-1]$，故处处秩为一；由 §3.5 两组恢复都可行，而第一压缩块分别为 $XB_1$ 与 $XB_2$，不相等。

<a id="result-02-02-02"></a>

## 02.02.02

<a id="def.targetRowSpace"></a>

### §3.1 目标行空间

[`Q1.Observer.Compression.targetRowSpace`](../Q1/Observer/Compression/Target/Definitions.lean#L18)

定义目标行空间 $S=\operatorname{row}(AN)$。

<a id="target.rows_eq_subset"></a>

### §3.2 行空间落入目标空间

[`Q1.Observer.Compression.rows_eq_and_subset_targetSpace`](../Q1/Observer/Compression/Proofs/Coordinates.lean#L72) · [命题](../Q1/Observer/Compression/Statements.lean#L104)

若 $H=LN$、$H_A=LAN$ 满足压缩代数与谱条件，则 $\operatorname{row}H_A=\operatorname{row}H$，且它包含于目标行空间 $S=\operatorname{row}(AN)$。

**证明思路**　代数条件给出 $\operatorname{row}H_A\le\operatorname{row}H$，谱条件在零频率给出秩相等，所以行空间相等；再由 $\operatorname{row}(LAN)\le\operatorname{row}(AN)$ 得到包含。

<a id="target.coordinates"></a>

### §3.3 空间坐标化

[`Q1.Observer.Compression.exists_target_coordinates`](../Q1/Observer/Compression/Proofs/Coordinates.lean#L99) · [命题](../Q1/Observer/Compression/Statements.lean#L114)

若 $(5a)(5b)$ 成立，且 $B_S$ 的行空间等于 $S=\operatorname{row}(AN)$，则存在 $\hat H,\hat H_A$ 使 $H=\hat HB_S$、$H_A=\hat H_AB_S$。

**证明思路**　由 §3.2 有 $\operatorname{row}H,\operatorname{row}H_A\le\operatorname{row}B_S$；逐行取左乘因子得到两个坐标矩阵。

<a id="target.combine"></a>

### §3.4 两种压缩的合并形式

[`Q1.Observer.Compression.combined_two_compressions`](../Q1/Observer/Compression/Proofs/Coordinates.lean#L129) · [命题](../Q1/Observer/Compression/Statements.lean#L126)

若 $B_S$ 行满秩、$H=\hat HB_S$、$H_A=\hat H_AB_S$ 且 $(5a)(5b)$ 成立，则存在 $\omega$、列满秩 $\hat X,\hat G$ 与行满秩 $T$，使 $\hat H=\hat XT$、$\hat H_A=\hat GT$，从而 $H=\hat XTB_S$、$H_A=\hat GTB_S$。

**证明思路**　右乘 $B_S$ 在行空间上单射，故 $\operatorname{row}\hat H=\operatorname{row}\hat H_A$；取 $\hat H$ 的列主元分解 $\hat H=\hat XT$，再用行空间包含把 $\hat H_A$ 写成 $\hat GT$。

<a id="target.recovery"></a>

### §3.5 坐标恢复

[`Q1.Observer.Compression.coordinate_recovery`](../Q1/Observer/Compression/Proofs/Coordinates.lean#L223) · [命题](../Q1/Observer/Compression/Statements.lean#L141)

若 $H=\hat HB_S$、$H_A=\hat H_AB_S$，则对每个频率 $\lambda$ 有 $P(\lambda)=(\lambda\hat H-\hat H_A)B_S$。

**证明思路**　代入 $H,H_A$ 的坐标表示并展开矩阵减法与数乘。

<a id="target.combined_recovery"></a>

### §3.6 两种压缩后的恢复

[`Q1.Observer.Compression.combined_coordinate_recovery`](../Q1/Observer/Compression/Proofs/Coordinates.lean#L240) · [命题](../Q1/Observer/Compression/Statements.lean#L150)

对任意频率 $\lambda$，有 $P(\lambda)=(\lambda\hat X-\hat G)TB_S$，其中 $P(\lambda)=\lambda(\hat XTB_S)-\hat GTB_S$。

**证明思路**　依次使用束恒等式，把 $TB_S$ 与 $T$ 分别提出来。

<a id="target.nonunique"></a>

### §3.7 坐标选择的非唯一性

[`Q1.Observer.Compression.coordinate_basis_nonunique`](../Q1/Observer/Compression/Proofs/Coordinates.lean#L262) · [命题](../Q1/Observer/Compression/Statements.lean#L160)

存在两个不同的行基与对应坐标矩阵，它们都有秩 $1$ 且恢复出同一个矩阵 $H$，但行基和坐标矩阵各自不同。

**证明思路**　取 $B_1=1$、$B_2=2$，坐标矩阵分别取 $\hat H_1=1$、$\hat H_2=1/2$；两种选择都恢复出 $H=1$，但 $B_1\ne B_2$、$\hat H_1\ne\hat H_2$。

<a id="result-02-03-01"></a>

## 02.03.01

<a id="def.fixedRowPairSpace"></a>

### §3.1 固定行对空间

[`Q1.Observer.Subspace.fixedRowPairSpace`](../Q1/Observer/Subspace/Definitions.lean#L32)

给定固定行块 $L_0$ 与核基 $N$，定义 $W_0=\rho(\operatorname{row}L_0)=\operatorname{row}(L_0N,\ L_0AN)$。

<a id="subspace.sandwich"></a>

### §3.2 夹逼

[`Q1.Observer.Subspace.sandwich`](../Q1/Observer/Subspace/Proofs/Quotient.lean#L25) · [命题](../Q1/Observer/Subspace/Statements.lean#L20)

对任意 $L=[L_0;R]$，有 $W_0\subseteq \rho(\operatorname{row}L)\subseteq \mathcal T_{\mathrm{pair}}$，且 $\dim\rho(\operatorname{row}L)\le\dim W_0+r$。

**证明思路**　把行对空间经 splitEquiv 写成 [N,AN] 的普通行空间，套用通用 Sandwich 夹逼定理。

<a id="def.relativeDimension"></a>

### §3.3 相对维数

[`Q1.Observer.Subspace.relativeDimension`](../Q1/Observer/Subspace/Definitions.lean#L42)

对子空间 $W_0,W$，定义 $t(W)=\dim W-\dim W_0$；当 $W_0\subseteq W$ 时它等于 $\dim(W/W_0)$。

<a id="def.SubspaceRealization"></a>

### §3.4 可实现性

[`Q1.Observer.Subspace.SubspaceRealization`](../Q1/Observer/Subspace/Definitions.lean#L51)

称 $R\in K^{r\times n}$ 实现 $W$，若 $\rho(\operatorname{row}[L_0;R])=W$，即 $\rho(\operatorname{row}R)+W_0=W$。

<a id="def.FeasibleSubspace"></a>

### §3.5 子空间可行性

[`Q1.Observer.Subspace.FeasibleSubspace`](../Q1/Observer/Subspace/Definitions.lean#L62)

称 $W$ 可行，若存在 $r,R$ 使 $W=\rho(\operatorname{row}[L_0;R])$ 且 $L=[L_0;R]$ 的压缩数据满足 $(5a)(5b)$。

<a id="subspace.sandwichConverse"></a>

### §3.6 可实现性的充要条件

[`Q1.Observer.Subspace.sandwich_converse`](../Q1/Observer/Subspace/Proofs/Quotient.lean#L72) · [命题](../Q1/Observer/Subspace/Statements.lean#L30)

子空间 $W$ 可由 $r$ 行自由块实现，当且仅当 $W_0\subseteq W\subseteq\mathcal T_{\mathrm{pair}}$ 且 $\dim W\le\dim W_0+r$。

**证明思路**　经 splitEquiv 回到普通行空间：若 $W_0\subseteq W\subseteq\operatorname{row}M$ 且维数不超过 $\dim W_0+r$，通用夹逼的逆命题给出列坐标块 $R$；再映射回去即得自由行实现。

<a id="def.minFreeRows"></a>

### §3.7 最小自由行数

[`Q1.Observer.Subspace.minFreeRows`](../Q1/Observer/Subspace/Definitions.lean#L77)

定义 $t_{\min}=q_{\min}-r_0\in\mathbb N\cup\{+\infty\}$；无可行设计时右侧为 $+\infty$。

<a id="def.minRelativeDim"></a>

### §3.8 最小相对维数

[`Q1.Observer.Subspace.minRelativeDim`](../Q1/Observer/Subspace/Definitions.lean#L85)

取所有由实自由行块 $R$ 实现且满足 $\mathrm{ValidRows}$ 的子空间，其相对维数 $\dim W-\dim W_0$ 的最小值；集合为空时取 $+\infty$。

<a id="subspace.minRelativeDim"></a>

### §3.8 最小相对维数

[`Q1.Observer.Subspace.minFreeRows_eq_minRelativeDim`](../Q1/Observer/Subspace/Proofs/MinRelative.lean#L39) · [命题](../Q1/Observer/Subspace/Statements.lean#L70)

若 $N$ 的列张成 $\ker[CA;C]$，则 $\min\{t(W):W\text{ 可行}\}=q_{\min}-r_0$；无可行设计时两边均取 $+\infty$。

**证明思路**　存在可行设计时，夹逼给出上界；对任意有效自由块，用可实现性反定理把自由行数化为相对维数 t(W)，再用 ValidRows 的行对空间同余引理保持有效性。空集情形由 qMin 与 minRelativeDim 同为 ⊤ 得到。

<a id="result-02-03-02"></a>

## 02.03.02

<a id="subspace.bounds"></a>

### §3.1 结构上下界

[`Q1.Observer.Subspace.finrank_bounds`](../Q1/Observer/Subspace/Proofs/Bounds.lean#L77) · [命题](../Q1/Observer/Subspace/Statements.lean#L42)

设 $W$ 可行且 $\omega=\dim\pi_1(W)>0$，则 $\omega+1\le\dim W\le2\omega$。

**证明思路**　π₂≤π₁ 与谱条件给出 π₁=π₂，于是 dim W≤2ω；代数闭域上的特征值论证给下界 ω+1≤dim W。

<a id="subspace.U_subset_S"></a>

### §3.2 第一投影含于目标空间

[`Q1.Observer.Subspace.U_subset_S`](../Q1/Observer/Subspace/Proofs/Bounds.lean#L101) · [命题](../Q1/Observer/Subspace/Statements.lean#L53)

若 $W$ 可行，则 $\pi_1(W)=\pi_2(W)$，且二者都包含于 $S=\operatorname{row}(AN)$。

**证明思路**　投影条件与零频率秩相等给 $\pi_1=\pi_2$；由 $W\subseteq T_{\mathrm{pair}}$ 取第二投影并识别为 $\operatorname{row}(AN)$。

<a id="subspace.inter"></a>

### §3.3 子空间落在交中

[`Q1.Observer.Subspace.W_subset_inter`](../Q1/Observer/Subspace/Proofs/Bounds.lean#L124) · [命题](../Q1/Observer/Subspace/Statements.lean#L61)

若 $W$ 可行，则 $W\subseteq\mathcal T_{\mathrm{pair}}\cap(S\times S)$。

**证明思路**　由可行性得 $W\subseteq T_{\mathrm{pair}}$；又 $W$ 嵌入 $\pi_1(W)\times\pi_2(W)$，配合 §3.2 的 $\pi_1,\pi_2\subseteq S$ 得 $W\subseteq S\times S$。

<a id="result-02-03-03"></a>

## 02.03.03

<a id="def.observableFilter"></a>

### §3.1 观测滤过

[`Q1.Observer.Subspace.observableFilter`](../Q1/Observer/Subspace/Definitions.lean#L99)

对 $j\ge0$ 定义 $\mathcal O_j=\operatorname{row}[C;CA;\dots;CA^{j-1}]$（$j\ge1$），并约定 $\mathcal O_0=0$；记 $\mathcal O=\mathcal O_n$。

<a id="subspace.kernelPreimage"></a>

### §3.2 核与原像

[`Q1.Observer.Subspace.kernel_preimage`](../Q1/Observer/Subspace/Proofs/MaxFeasible.lean#L32) · [命题](../Q1/Observer/Subspace/Statements.lean#L77)

令 $\rho=\rho_N$。若 $N$ 的列张成 $\ker[CA;C]$，则 $\ker\rho\subseteq\mathcal O_2\subseteq\mathcal O$，且 $\rho^{-1}(\rho(\mathcal O))=\mathcal O$。

**证明思路**　$\ker\rho\subseteq\mathcal O_2$ 由二阶滤过与核矩阵的行空间等式识别得到；$\mathcal O_2\subseteq\mathcal O$ 来自滤过单调；原像等式由观测子空间的原像映射恒等式与 $\ker\rho\subseteq\mathcal O$ 得到。

<a id="def.maxFeasiblePairSpace"></a>

### §3.3 最大可行候选

[`Q1.Observer.Subspace.maxFeasiblePairSpace`](../Q1/Observer/Subspace/Definitions.lean#L114)

最大可行行空间 $W_{\max}$ 是观测空间 $\mathcal O$ 在公共行对映射 $\rho$ 下的像；下面证明它可行且包含所有可行的 $W$。

<a id="subspace.maximalFeasible"></a>

### §3.4 最大可行空间

[`Q1.Observer.Subspace.maximal_feasible_space`](../Q1/Observer/Subspace/Proofs/MaxFeasible.lean#L66) · [命题](../Q1/Observer/Subspace/Statements.lean#L90)

任意满足 $H_A\subseteq H$ 与逐频率秩条件的行对空间 $\operatorname{row}(H,H_A)$ 都包含于 $W_{\max}=\rho(\mathcal O)$。

**证明思路**　将行对空间写成某行空间在 $\rho$ 下的像；压缩条件给出 $\pi_2\le\pi_1$ 与谱维数相等。观测对空间的最大性说明该行空间落在观测空间内，再取像。

<a id="subspace.fixedRowsTest"></a>

### §3.5 固定行包含检验

[`Q1.Observer.Subspace.fixedRows_le_maxFeasible_iff`](../Q1/Observer/Subspace/Proofs/MaxFeasible.lean#L85) · [命题](../Q1/Observer/Subspace/Statements.lean#L101)

$W_0\subseteq W_{\max}$ 当且仅当 $\operatorname{row}L_0\subseteq\mathcal O$。

**证明思路**　把 $W_0$ 写成 $\operatorname{row}L_0$ 在 $\rho$ 下的像；由原像识别，像的包含等价于源行空间包含于 $\mathcal O$。

<a id="result-02-04-01"></a>

## 02.04.01

<a id="def.targetRelativeDim"></a>

### §3.1 最大目标维数

[`Q1.Observer.MinimalOrder.targetRelativeDim`](../Q1/Observer/MinimalOrder/Definitions.lean#L25)

若存在可行设计，则 $m=\dim(W_{\max}/W_0)=t(W_{\max})$；若不存在可行设计，约定 $m=+\infty$。

<a id="minimal.upperBound"></a>

### §3.2 结构上界

[`Q1.Observer.MinimalOrder.tMin_le_two_ell`](../Q1/Observer/MinimalOrder/Proofs/UpperBound.lean#L57) · [命题](../Q1/Observer/MinimalOrder/Statements.lean#L18)

若 $N$ 的列张成 $\ker[CA;C]$ 且存在可行设计，则 $t_{\min}\le2\ell$，其中 $\ell=\dim\operatorname{row}(AN)$。

**证明思路**　取首个可行设计的自由块并复化其压缩行对空间；复化保持维数，ValidRows 的复谱条件给出 $W$ 的投影等式，因而维数不超过 $2\ell$。再结合 minFreeRows = minRelativeDim。

<a id="minimal.saturationTarget"></a>

### §3.3 饱和阈值（m）

[`Q1.Observer.MinimalOrder.DEC_saturation_slot_targetDim`](../Q1/Observer/MinimalOrder/Proofs/TargetDim.lean#L194) · [命题](../Q1/Observer/MinimalOrder/Statements.lean#L37)

存在可行设计时，对 $q\ge r_0+m$ 有 $\mathrm{DEC}(r_0+m)\iff\mathrm{DEC}(q)$，其中 $m=\dim(W_{\max}/W_0)$。

**证明思路**　任意可行自由块的压缩空间都包含于 $W_{\max}$，故 tMin ≤ m；由阈值定理得到 r₀+m 可行，再由饱和性向上延伸。

<a id="minimal.saturationTwoEll"></a>

### §3.3 饱和阈值（2ℓ）

[`Q1.Observer.MinimalOrder.DEC_saturation_slot_two_ell`](../Q1/Observer/MinimalOrder/Proofs/Saturation.lean#L21) · [命题](../Q1/Observer/MinimalOrder/Statements.lean#L27)

若 $N$ 的列张成 $\ker[CA;C]$ 且 $q\ge r_0+2\ell$，则 $\mathrm{DEC}(r_0+2\ell)\iff\mathrm{DEC}(q)$，其中 $\ell=\dim\operatorname{row}(AN)$。

**证明思路**　由 §3.4 阈值定理，两边都等价于 tMin ≤ 自由行数。可行时结构上界给 tMin ≤ 2ℓ ≤ q-r₀；不可行时 tMin = ⊤，两边均为假。

<a id="minimal.threshold"></a>

### §3.4 最小阶阈值定理

[`Q1.Observer.MinimalOrder.qMin_threshold`](../Q1/Observer/MinimalOrder/Proofs/Threshold.lean#L20) · [命题](../Q1/Observer/MinimalOrder/Statements.lean#L13)

存在可行设计时 $t_{\min}$ 有限，且对每个 $r\ge0$，$\mathrm{DEC}(r_0+r)$ 等价于 $t_{\min}\le r$；不存在可行设计时两边均不成立。

**证明思路**　可行时把 qMin 写成首个可行行数 q₀：q₀≤r₀+r ↔ q₀-r₀≤r；反向由首个可行行数沿饱和性扩展。无可行设计时 tMin=⊤，不等式为假。

<a id="result-02-04-02"></a>

## 02.04.02

<a id="def.fixedDimension"></a>

### §3.1 固定空间维数

[`Q1.Observer.MinimalOrder.Spectral.fixedDimension`](../Q1/Observer/MinimalOrder/Spectral/Definitions.lean#L31)

对固定行对空间 $W_0$，定义 $s_0=\dim W_0$。

<a id="def.targetDimension"></a>

### §3.1 目标空间维数

[`Q1.Observer.MinimalOrder.Spectral.targetDimension`](../Q1/Observer/MinimalOrder/Spectral/Definitions.lean#L22)

对固定行对空间 $W_0$，定义 $a=\dim(\pi_1 W_0+\pi_2 W_0)$。

<a id="spectral.extensionBounds"></a>

### §3.2 谱下界（实空间）

[`Q1.Observer.MinimalOrder.Spectral.spectral_extension_bounds`](../Q1/Observer/MinimalOrder/Spectral/Proofs/LowerBound.lean#L67) · [命题](../Q1/Observer/MinimalOrder/Spectral/Statements.lean#L28)

设 $W_0\ne0$、$W_0\subseteq W$、$\pi_2W\subseteq\pi_1W$，且 $W$ 的复化对所有复频率满足谱条件，则 $a\le\omega<\dim W$（等价于 $\omega\le s_0+t-1$）。

**证明思路**　把实投影与复谱条件经复化构造搬到复空间，用实空间的结构下界得到 $\omega+1\le\dim W$；又 $\pi_1W_0+\pi_2W_0\le\pi_1W$。

<a id="spectral.lowerBound"></a>

### §3.2 谱下界（复形式）

[`Q1.Observer.MinimalOrder.Spectral.spectral_extension_lower_bound`](../Q1/Observer/MinimalOrder/Spectral/Proofs/LowerBound.lean#L26) · [命题](../Q1/Observer/MinimalOrder/Spectral/Statements.lean#L15)

设 $W_0\ne0$、$W_0\subseteq W$、$\pi_2W\subseteq\pi_1W$，且 $W$ 对所有复谱频率满足投影维数条件，则 $\dim(\pi_1W_0+\pi_2W_0)+1-\dim W_0\le\dim W-\dim W_0$。

**证明思路**　由结构下界 $\omega+1\le\dim W$ 与 $\pi_1W_0+\pi_2W_0\le\pi_1W$，比较 $\dim W_0\le\dim W$ 后的自然数减法。

<a id="spectral.qMinLowerBound"></a>

### §3.2 谱下界（最小阶）

[`Q1.Observer.MinimalOrder.Spectral.qMin_spectral_lower_bound`](../Q1/Observer/MinimalOrder/Spectral/Proofs/QMinLower.lean#L30) · [命题](../Q1/Observer/MinimalOrder/Spectral/Statements.lean#L63)

若 $N$ 的列张成 $\ker[CA;C]$ 且 $W_0\ne0$，则 $q_{\min}\ge r_0+a+1-s_0$，其中 $a=\dim(\pi_1W_0+\pi_2W_0)$、$s_0=\dim W_0$。

**证明思路**　对任意有效自由行块 $R$，其压缩空间 W 的复化满足谱条件；由实空间谱下界得 $a+1-s_0\le\dim W-s_0\le r$。取首个可行自由块并令 $r=q_0-r_0$ 即得。

<a id="spectral.tightIffProjectionDim"></a>

### §3.5 紧性的等价形式

[`Q1.Observer.MinimalOrder.Spectral.tight_iff_projection_dim`](../Q1/Observer/MinimalOrder/Spectral/Proofs/Tightness.lean#L30) · [命题](../Q1/Observer/MinimalOrder/Spectral/Statements.lean#L44)

设 $W_0\ne0$ 且 $a-s_0+1>0$，下界取到（最小相对维数为 $a-s_0+1$）当且仅当存在可行 $W$ 满足 $\pi_1W=\pi_2W=\pi_1W_0+\pi_2W_0$、$\dim W=a+1$ 且所有复频率投影维数为 $a$。

**证明思路**　由 IsLeast 取达到下界的 $W$，用谱下界与结构上界挤压出 $\dim W=a+1$ 及两个投影等于 $E$；反过来验证该 $W$ 达到下界，且任意可行扩张由谱下界给出相对维数不小于下界。

<a id="def.graphSubspace"></a>

### §3.6 图扩张

[`Q1.Observer.MinimalOrder.Spectral.graphSubspace`](../Q1/Observer/MinimalOrder/Spectral/Definitions.lean#L67)

对线性映射 $G:E\to E$ 与 $b\in E$，定义实图空间 $W(G,b)=\{(h, Gh+\alpha b):h\in E, \alpha\in\mathbb R\}$. 其中 $G,b$ 均取在实空间 $E$ 上；其复化用于涉及复频率 $\lambda$ 的条件。

<a id="spectral.graphSubspaceRange"></a>

### §3.6 图扩张作为线性映射像

[`Q1.Observer.MinimalOrder.Spectral.graphSubspace_eq_graphMap_range`](../Q1/Observer/MinimalOrder/Spectral/Proofs/GraphCriteria.lean#L23) · [命题](../Q1/Observer/MinimalOrder/Spectral/Statements.lean#L75)

对实线性映射 $G:E\to E$ 与 $b\in E$，图空间 $W(G,b)=\{(h,Gh+\alpha b):h\in E,\alpha\in\mathbb R\}$ 等于线性映射 $(h,\alpha)\mapsto(h,Gh+\alpha b)$ 的像。

**证明思路**　张成的集合与线性映射的像都等于所有满足第二坐标等于 $Gh+\alpha b$ 的点；逐点展开参数化。

<a id="spectral.graphRankIff"></a>

### §3.7 图谱条件与显式秩

[`Q1.Observer.MinimalOrder.Spectral.graph_spectral_iff_rank`](../Q1/Observer/MinimalOrder/Spectral/Proofs/GraphCriteria.lean#L148) · [命题](../Q1/Observer/MinimalOrder/Spectral/Statements.lean#L81)

对实图空间 $W(G,b)$，其复化上所有频率的谱投影维数条件，等价于对所有 $\lambda\in\mathbb C$ 有 $\dim_{\mathbb C}((\lambda I-G)E+\operatorname{span}b)=\dim_{\mathbb R}E$。

**证明思路**　由复化后的方向投影公式把方向投影写成 $(zI-G)E+\operatorname{span}b$，并识别第一投影复化的维数为 $\dim E$。

<a id="spectral.tightExistsGraphRank"></a>

### §3.7 显式秩紧性判据

[`Q1.Observer.MinimalOrder.Spectral.tight_iff_exists_graph_rank`](../Q1/Observer/MinimalOrder/Spectral/Proofs/GraphCriteria.lean#L232) · [命题](../Q1/Observer/MinimalOrder/Spectral/Statements.lean#L110)

设 $W_0\ne0$ 且 $a-s_0+1>0$（这里 $E=\pi_1W_0+\pi_2W_0=\top$）。则 $t_{\min}=\dim E-s_0+1$ 当且仅当存在 $b\ne0$、$G:E\to E$，使 $W_0\subseteq W(G,b)\subseteq T$ 且 $\operatorname{rank}[\lambda I-G\ \ b]=\dim E$ 对所有 $\lambda\in\mathbb C$ 成立。

**证明思路**　由核心图扩张判据把可行性翻译为图空间包含与谱条件；再用图扩张的显式秩判据换成秩形式。

<a id="spectral.tightGraphIff"></a>

### §3.7 图扩张紧性判据

[`Q1.Observer.MinimalOrder.Spectral.tight_graph_iff`](../Q1/Observer/MinimalOrder/Spectral/Proofs/GraphCriteria.lean#L51) · [命题](../Q1/Observer/MinimalOrder/Spectral/Statements.lean#L92)

当 $W_0\ne0$ 且下界为正时，最小相对维数取到 $a-s_0+1$ 当且仅当存在 $b\ne0$、线性映射 $G:\pi_1W_0+\pi_2W_0\to$ 自身，使其图扩张嵌入后是可行空间。

**证明思路**　由紧性投影维数形式得到维数 $a+1$、投影为 $U$ 的可行 $W$；由满投影与维数抽取图参数 $(G,b)$。反向由图映射的维数与谱条件验证得到最小性。

<a id="result-02-05-01"></a>

## 02.05.01

<a id="def.rationalBasisExtension"></a>

### §3.1 基扩张

[`Q1.Complexity.Rational.basisExtension`](../Q1/Complexity/Rational/Definitions.lean#L97)

定义基扩张工具的 Lean 接口：在存在前 r 行等于给定 R 的可逆矩阵时选取一个，否则返回零矩阵。

<a id="def.rationalInnerInverse"></a>

### §3.1 广义逆

[`Q1.Complexity.Rational.innerInverse`](../Q1/Complexity/Rational/Definitions.lean#L111)

定义广义逆工具的 Lean 接口：在存在满足 MGM=M 的矩阵时选取一个，否则返回零矩阵。

<a id="def.rationalIntersectionBasis"></a>

### §3.1 交空间基

[`Q1.Complexity.Rational.intersectionBasis`](../Q1/Complexity/Rational/Definitions.lean#L68)

取两个矩阵行空间之交的一组有限基，将其基向量按行排成矩阵。

<a id="def.rationalKernelBasis"></a>

### §3.1 核基

[`Q1.Complexity.Rational.kernelBasis`](../Q1/Complexity/Rational/Definitions.lean#L50)

对任一矩阵，取核空间的一组有限基，把每个基向量排成一列。

<a id="def.rationalQuotientBasis"></a>

### §3.1 商空间基

[`Q1.Complexity.Rational.quotientBasis`](../Q1/Complexity/Rational/Definitions.lean#L125)

定义商空间基工具的 Lean 接口：在存在 W 内与 W₀ 互补的向量组时选取一个，否则返回零矩阵。

<a id="def.rationalRankFactor"></a>

### §3.1 秩分解

[`Q1.Complexity.Rational.rankFactor`](../Q1/Complexity/Rational/Definitions.lean#L79)

定义秩分解工具的 Lean 接口：以行基为第二因子，在存在左因子时选取一个，否则返回零因子；其正确性由后续命题证明。

<a id="def.rationalRowBasis"></a>

### §3.1 行基

[`Q1.Complexity.Rational.rowBasis`](../Q1/Complexity/Rational/Definitions.lean#L38)

对任一矩阵，取行空间的一组有限基，把每个基向量按行排成矩阵。

<a id="def.rationalSolveLinear"></a>

### §3.1 线性方程工具

[`Q1.Complexity.Rational.solveLinear`](../Q1/Complexity/Rational/Definitions.lean#L142)

对线性方程 Ax=b，有解时返回一个解，无解时返回 none。

<a id="def.rationalSumBasis"></a>

### §3.1 和空间基

[`Q1.Complexity.Rational.sumBasis`](../Q1/Complexity/Rational/Definitions.lean#L59)

对纵向拼接的矩阵取行空间基，得到两个矩阵行空间之和的一组行基。

<a id="rational.basisExtensionSpec"></a>

### §3.1 基扩张正确性

[`Q1.Complexity.Rational.basisExtension_spec`](../Q1/Complexity/Rational/Proofs/Tools.lean#L526) · [命题](../Q1/Complexity/Rational/Statements.lean#L82)

若 $R\in\mathbb Q^{r\times n}$ 的行线性无关且 $r\le n$，则 $\operatorname{basisExtension}R$ 可逆且前 $r$ 行等于 $R$。

**证明思路**　用有限基扩张把线性无关行族扩充为全空间基，取基向量矩阵；其可逆性由行线性无关得到，原行保持不变。

<a id="rational.kernelBasisIndependent"></a>

### §3.1 核基线性无关

[`Q1.Complexity.Rational.kernelBasis_linearIndependent`](../Q1/Complexity/Rational/Proofs/Tools.lean#L310) · [命题](../Q1/Complexity/Rational/Statements.lean#L103)

核基矩阵的各列线性无关。

**证明思路**　核基列来自核空间的一组有限基；由基数与张成维数的判据得到线性无关。

<a id="rational.quotientBasisSpec"></a>

### §3.1 商空间基正确性

[`Q1.Complexity.Rational.quotientBasis_spec`](../Q1/Complexity/Rational/Proofs/Tools.lean#L613) · [命题](../Q1/Complexity/Rational/Statements.lean#L89)

若子空间满足 $W_0\subseteq W$，则商空间基工具返回的矩阵行属于 $W$，其张成与 $W_0$ 的和为 $W$、交为零。

**证明思路**　在 $W$ 内对 $W_0$ 的子模取补空间，用补空间的基作为商基代表；补空间分解给出和与交性质。

<a id="rational.rowBasisIndependent"></a>

### §3.1 行基线性无关

[`Q1.Complexity.Rational.rowBasis_linearIndependent`](../Q1/Complexity/Rational/Proofs/Tools.lean#L35) · [命题](../Q1/Complexity/Rational/Statements.lean#L97)

行基矩阵的各行线性无关。

**证明思路**　行基由原矩阵行向量中选取的线性无关族构成。

<a id="rational.add"></a>

### §3.2 有理矩阵加法位长

[`Q1.Complexity.Rational.BitsMatrix_add_le`](../Q1/Complexity/Rational/Proofs/Bounds.lean#L164) · [命题](../Q1/Complexity/Rational/Statements.lean#L31)

对同型有理矩阵 $X,Y$，有 $\operatorname{Bits}(X+Y)\le1+\operatorname{Bits}X+\operatorname{Bits}Y$。

**证明思路**　逐项使用有理数加法位长估计，再对矩阵元素取最大值。

<a id="rational.bitsMatrix"></a>

### §3.2 有理矩阵 bits 与 Bits

[`Q1.Complexity.Rational.bitsMatrix_le_two_mul_BitsMatrix`](../Q1/Complexity/Rational/Proofs/Bounds.lean#L37) · [命题](../Q1/Complexity/Rational/Statements.lean#L14)

对有理矩阵 $X\in\mathbb Q^{m\times n}$，$\operatorname{bits}(X)\le2mn\,\operatorname{Bits}(X)$。

**证明思路**　逐项使用 $\operatorname{bits}(q)\le2\operatorname{Bits}(q)$ 并对矩阵全部元素求和。

<a id="rational.fromCols"></a>

### §3.2 列拼接位长

[`Q1.Complexity.Rational.BitsMatrix_fromCols_fin_le`](../Q1/Complexity/Rational/Proofs/Bounds.lean#L235) · [命题](../Q1/Complexity/Rational/Statements.lean#L48)

按列拼接两个有理矩阵并使用标准求和等价重排列指标后，$\operatorname{Bits}$ 不超过两者的最大值。

**证明思路**　重排后列指标来自两个和项，对每个索引分别归约到 $A$ 或 $B$ 的逐项界。

<a id="rational.fromRows"></a>

### §3.2 行拼接位长

[`Q1.Complexity.Rational.BitsMatrix_fromRows_fin_le`](../Q1/Complexity/Rational/Proofs/Bounds.lean#L211) · [命题](../Q1/Complexity/Rational/Statements.lean#L41)

按行拼接两个有理矩阵并使用标准求和等价重排行指标后，$\operatorname{Bits}$ 不超过两者的最大值。

**证明思路**　重排后行指标来自两个和项，对每个索引分别归约到 $A$ 或 $B$ 的逐项界。

<a id="rational.mul"></a>

### §3.2 有理矩阵乘法位长

[`Q1.Complexity.Rational.BitsMatrix_mul_le`](../Q1/Complexity/Rational/Proofs/Bounds.lean#L137) · [命题](../Q1/Complexity/Rational/Statements.lean#L25)

对 $X\in\mathbb Q^{m\times t}$、$Y\in\mathbb Q^{t\times n}$，有 $\operatorname{Bits}(XY)\le(t+1)(\operatorname{Bits}X+\operatorname{Bits}Y+1)$。

**证明思路**　逐项把乘积展开为 $t$ 项之和；每项乘积的位长由乘法估计控制，再对有限和用归纳得到的加法估计。

<a id="rational.rowClear"></a>

### §3.2 逐行清分母位长

[`Q1.Complexity.Rational.BitsMatrixInt_rowClear_le`](../Q1/Complexity/Rational/Proofs/Bounds.lean#L259) · [命题](../Q1/Complexity/Rational/Statements.lean#L55)

逐行清分母所得整数矩阵满足 $\operatorname{Bits}(M_{\mathrm{clear}})\le(n+1)\operatorname{Bits}M$。

**证明思路**　每个元素是分子乘以行分母除以该元素分母；分母的最小公倍数受所有分母位长之和控制。

<a id="rational.transpose"></a>

### §3.2 转置保持位长

[`Q1.Complexity.Rational.BitsMatrix_transpose`](../Q1/Complexity/Rational/Proofs/Bounds.lean#L188) · [命题](../Q1/Complexity/Rational/Statements.lean#L36)

转置不改变有理矩阵的 $\operatorname{Bits}$：$\operatorname{Bits}(M^{\mathsf T})=\operatorname{Bits}M$。

**证明思路**　两组行列指标求和交换，逐项位长不变。

<a id="rational.hadamard"></a>

### §3.3 Hadamard 行列式界

[`Q1.Complexity.Rational.hadamard_det_bound`](../Q1/Complexity/Rational/Proofs/Bounds.lean#L76) · [命题](../Q1/Complexity/Rational/Statements.lean#L19)

若整数方阵 $D\in\mathbb Z^{s\times s}$ 的每项绝对值不超过 $B$，则 $|\det D|\le s^{s/2}B^s$。

**证明思路**　把列向量看成 $\mathbb R^s$ 中的向量，使用标准正交基的体积形式；每列范数不超过 $\sqrt{s}B$，行列式绝对值不超过列范数之积。

<a id="bareiss.minorBits"></a>

### §3.4 Bareiss 子式高度界

[`Q1.Complexity.Rational.Bareiss.bitsInt_bMinor_le_size`](../Q1/Complexity/Rational/Proofs/BareissBounds.lean#L132) · [命题](../Q1/Complexity/Rational/Bareiss/Statements.lean#L14)

若整数 $N\times N$ 矩阵 $M$ 的每个元素绝对值小于 $2^b$，且 $\omega\le N$，则任意 $\omega\times\omega$ 子式满足 $\operatorname{bits}(\det M_{r,c})\le Nb+N\operatorname{bits}(N)+1$。

**证明思路**　使用 Leibniz 行列式界与阶乘位长估计，对 $\omega\le N$ 取统一上界。

<a id="rational.rowBasisBits"></a>

### §3.5 RowBasis 最大分量位长

[`Q1.Complexity.Rational.BitsMatrix_rowBasis_le`](../Q1/Complexity/Rational/Proofs/Tools.lean#L53) · [命题](../Q1/Complexity/Rational/Statements.lean#L60)

对有理矩阵 $M\in\mathbb Q^{m\times n}$，从原矩阵行向量中选出的行空间基矩阵 $R_M$ 满足 $\operatorname{Bits}(R_M)\le\operatorname{Bits}(M)$。

**证明思路**　行基工具的每个元素都取自原矩阵的某一行；逐项比较最大分量位长即可。

<a id="rational.rowBasisTotalBits"></a>

### §3.5 RowBasis 总位长

[`Q1.Complexity.Rational.bitsMatrix_rowBasis_le`](../Q1/Complexity/Rational/Proofs/Tools.lean#L80) · [命题](../Q1/Complexity/Rational/Statements.lean#L65)

对有理矩阵 $M\in\mathbb Q^{m\times n}$，从原矩阵行向量中选出的行空间基矩阵 $R_M$ 满足 $\operatorname{bits}(R_M)\le\operatorname{bits}(M)$。

**证明思路**　选出的是原矩阵中互不相同的若干行；按这些行求和不超过对所有行求和。

<a id="rational.sumBasisBits"></a>

### §3.5 SumBasis 最大分量位长

[`Q1.Complexity.Rational.BitsMatrix_sumBasis_le`](../Q1/Complexity/Rational/Proofs/Tools.lean#L124) · [命题](../Q1/Complexity/Rational/Statements.lean#L70)

对有理矩阵 $A,B$，行空间和基 $\operatorname{sumBasis}A B$ 满足 $\operatorname{Bits}(\operatorname{sumBasis}A B)\le\max(\operatorname{Bits}A,\operatorname{Bits}B)$。

**证明思路**　和空间基从纵向拼接的行中选出；每个元素属于 $A$ 或 $B$ 的一行，逐项取最大值界。

<a id="rational.sumBasisTotalBits"></a>

### §3.5 SumBasis 总位长

[`Q1.Complexity.Rational.bitsMatrix_sumBasis_le`](../Q1/Complexity/Rational/Proofs/Tools.lean#L165) · [命题](../Q1/Complexity/Rational/Statements.lean#L76)

对有理矩阵 $A,B$，行空间和基 $\operatorname{sumBasis}A B$ 满足 $\operatorname{bits}(\operatorname{sumBasis}A B)\le\operatorname{bits}A+\operatorname{bits}B$。

**证明思路**　选出的互异原行构成拼接矩阵行指标的一个子集；子集位长和不超过全部行之和。

<a id="result-02-05-02"></a>

## 02.05.02

<a id="def.systemData"></a>

### §3.1 系统结构数据

[`Q1.Complexity.Rational.Systems.systemData`](../Q1/Complexity/Rational/Systems/Definitions.lean#L126)

给定有理系统矩阵 $A,C,L_0$，令 $N=\operatorname{KernelBasis}([C;CA])$，并定义 $AN$、$H_0=L_0N$、$H_{A,0}=L_0AN$、$M_{\mathrm{pair}}=[N\ AN]$、$M_{\mathrm{pair}}^{-}$、$B_S=\operatorname{RowBasis}(AN)$、$B_T=\operatorname{RowBasis}(M_{\mathrm{pair}})$、$B_O=\operatorname{RowBasis}(O)$、$W_0$ 与 $W_{\max}$；将这些矩阵组成的系统结构数据记为 $D_{\mathrm{sys}}$。

<a id="result-02-05-04"></a>

## 02.05.04

<a id="def.subspaceBits"></a>

### §3.1 子空间基的位长

[`Q1.Complexity.Rational.Subspace.subspaceBits`](../Q1/Complexity/Rational/Subspace/Definitions.lean#L20)

若子空间 $W=\operatorname{row}B_W$ 由一个有理行基矩阵 $B_W$ 给出，则定义 $\operatorname{bits}(W)=\operatorname{bits}(B_W)$；该量依赖所选行基。
