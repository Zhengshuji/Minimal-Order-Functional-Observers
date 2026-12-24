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

[`Q1.Observer.Compression.coordinate_recovery`](../Q1/Observer/Compression/Proofs/Coordinates.lean#L222) · [命题](../Q1/Observer/Compression/Statements.lean#L141)

若 $H=\hat HB_S$、$H_A=\hat H_AB_S$，则对每个频率 $\lambda$ 有 $P(\lambda)=(\lambda\hat H-\hat H_A)B_S$。

**证明思路**　代入 $H,H_A$ 的坐标表示并展开矩阵减法与数乘。

<a id="target.combined_recovery"></a>

### §3.6 两种压缩后的恢复

[`Q1.Observer.Compression.combined_coordinate_recovery`](../Q1/Observer/Compression/Proofs/Coordinates.lean#L239) · [命题](../Q1/Observer/Compression/Statements.lean#L150)

对任意频率 $\lambda$，有 $P(\lambda)=(\lambda\hat X-\hat G)TB_S$，其中 $P(\lambda)=\lambda(\hat XTB_S)-\hat GTB_S$。

**证明思路**　依次使用束恒等式，把 $TB_S$ 与 $T$ 分别提出来。

<a id="target.nonunique"></a>

### §3.7 坐标选择的非唯一性

[`Q1.Observer.Compression.coordinate_basis_nonunique`](../Q1/Observer/Compression/Proofs/Coordinates.lean#L261) · [命题](../Q1/Observer/Compression/Statements.lean#L160)

存在两个不同的行基与对应坐标矩阵，它们都有秩 $1$ 且恢复出同一个矩阵 $H$，但行基和坐标矩阵各自不同。

**证明思路**　取 $B_1=1$、$B_2=2$，坐标矩阵分别取 $\hat H_1=1$、$\hat H_2=1/2$；两种选择都恢复出 $H=1$，但 $B_1\ne B_2$、$\hat H_1\ne\hat H_2$。
