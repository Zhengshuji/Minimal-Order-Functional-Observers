# Section 01 · LeanArchitect

[数学蓝图](../blueprint/Foundations.md) · [陈述与证明依赖](foundations.graph.md) · [逐项审计](../lean/Q1/Audit/Foundations.lean)

每个节点对应 Lean 声明上的蓝图注解。定理另有独立的命题规格。

<a id="result-01-01-01"></a>

## 01.01.01

<a id="def.SystemData"></a>

### §3.1 系统数据

[`Q1.Observer.Model.SystemData`](../lean/Q1/Observer/Model/Definitions.lean#L33)

给定实矩阵 $A,C,L_0$，列数为 $n$，行数依次为 $n,p,r_0$。固定块允许有相关行。

<a id="def.complexify"></a>

### §3.1 复化

[`Q1.Observer.Model.complexify`](../lean/Q1/Observer/Model/Definitions.lean#L43)

逐项沿 $\mathbb R\hookrightarrow\mathbb C$ 映射矩阵，记像为 $M_{\mathbb C}$。

<a id="def.rowSpace"></a>

### §3.1 行空间

[`Q1.LinearAlgebra.RowCore.rowSpace`](../lean/Q1/LinearAlgebra/RowCore/Definitions.lean#L10)

域 $K$ 上，$\operatorname{row}M$ 为所有行在 $K^n$ 中张成的子空间。

<a id="def.rankConditionA"></a>

### §3.2 代数条件

[`Q1.Observer.Model.rankConditionA`](../lean/Q1/Observer/Model/Definitions.lean#L51)

令 $D=[CA;C]$，在复化后要求 $\operatorname{rank}[LA;L;D]=\operatorname{rank}[L;D]$。

<a id="def.rankConditionB"></a>

### §3.2 谱条件

[`Q1.Observer.Model.rankConditionB`](../lean/Q1/Observer/Model/Definitions.lean#L62)

令 $D=[CA;C]$，对每个 $\lambda\in\mathbb C$ 要求 $\operatorname{rank}[\lambda L-LA;D]=\operatorname{rank}[L;D]$，各块均复化。

<a id="observer.algebraicLift"></a>

### §3.2 代数条件换域

[`Q1.Observer.Model.rankConditionA_iff_complex`](../lean/Q1/Observer/Model/Proofs/ComplexRank.lean#L11) · [命题](../lean/Q1/Observer/Model/Statements.lean#L15)

对有限行实矩阵，条件 (5a) 等价于用复矩阵乘积 $L_{\mathbb C}A_{\mathbb C},C_{\mathbb C}A_{\mathbb C}$ 计算同一秩等式。

**证明思路**　复化保持有限和与乘法，逐项展开两个乘积再代入。

<a id="observer.replace"></a>

### §3.2 行空间替换

[`Q1.Observer.Model.rankConditions_congr_of_rowSpace_eq`](../lean/Q1/Observer/Model/Internal/Feasibility.lean#L87) · [命题](../lean/Q1/Observer/Model/Statements.lean#L39)

固定实矩阵 $A,C$，若 $\operatorname{row} L=\operatorname{row} L'$，则两条秩条件的合取对两块等价，行数可以不同。

**证明思路**　复化保持行空间相等。右乘 $A$ 及 $\lambda I-A$ 的像分别相等，加上相同行空间 $\operatorname{row}[CA;C]$ 后比较维数。

<a id="observer.spectralLift"></a>

### §3.2 谱条件换域

[`Q1.Observer.Model.rankConditionB_iff_complex`](../lean/Q1/Observer/Model/Proofs/ComplexRank.lean#L29) · [命题](../lean/Q1/Observer/Model/Statements.lean#L30)

条件 (5b) 等价于先复化再相乘所得的谱条件，频率遍历整个 $\mathbb C$。

**证明思路**　对每个频率用复化与矩阵乘法交换，保留全称量词。

<a id="def.Feasible"></a>

### §3.3 总行数可行性

[`Q1.Observer.Model.Feasible`](../lean/Q1/Observer/Model/Definitions.lean#L91)

要求 $q\ge r_0$ 且存在有效的 $q-r_0$ 行自由块。

<a id="def.FeasibleFree"></a>

### §3.3 自由行可行性

[`Q1.Observer.Model.FeasibleFree`](../lean/Q1/Observer/Model/Definitions.lean#L83)

存在有效的 $r$ 行自由块。

<a id="def.ValidRowBlock"></a>

### §3.3 规定行输出

[`Q1.Observer.Model.ValidRowBlock`](../lean/Q1/Observer/Model/Definitions.lean#L99)

总行数 $q\ge r_0$，给定的 $R$ 恰有 $q-r_0$ 行且有效。

<a id="def.ValidRows"></a>

### §3.3 同一见证

[`Q1.Observer.Model.ValidRows`](../lean/Q1/Observer/Model/Definitions.lean#L73)

自由块 $R\in\mathbb R^{r\times n}$ 有效，当且仅当 $L=[L_0;R]$ 同时满足两条秩条件。

<a id="def.qMin"></a>

### §3.3 最小总行数

[`Q1.Observer.Model.qMin`](../lean/Q1/Observer/Model/Definitions.lean#L122)

取所有可行总行数的最小值，空集取 $+\infty$。

<a id="def.BoundedWindow"></a>

### §3.4 有界窗口

[`Q1.Observer.Model.BoundedWindow`](../lean/Q1/Observer/Model/Definitions.lean#L130)

取自然数端点 $r_0\le a\le b$。

<a id="def.ord"></a>

### §3.5 观测器阶

[`Q1.Observer.Model.ord`](../lean/Q1/Observer/Model/Definitions.lean#L141)

定义 $\operatorname{ord}(L)=\operatorname{rank}_{\mathbb R} L$。

<a id="def.orderSpectrum"></a>

### §3.5 阶谱

[`Q1.Observer.Model.orderSpectrum`](../lean/Q1/Observer/Model/Definitions.lean#L149)

所有可行总行数及其有效自由块所实现的阶组成的集合。

<a id="def.functionalObservable"></a>

### §3.6 功能可观测性

[`Q1.Observer.Model.functionalObservable`](../lean/Q1/Observer/Model/Definitions.lean#L162)

要求 $\operatorname{row} L_0\subseteq\mathcal O_C$。

<a id="def.obsStage"></a>

### §3.6 可观测滤过

[`Q1.ControlTheory.Observability.obsStage`](../lean/Q1/ControlTheory/Observability/Definitions.lean#L39)

任意域上令 $V_0=0$，$V_{i+1}=\operatorname{row} C+V_i A$。

<a id="def.observableDim"></a>

### §3.6 可观测维数

[`Q1.ControlTheory.Observability.observableDim`](../lean/Q1/ControlTheory/Observability/Definitions.lean#L30)

记 $n_0=\dim\mathcal O_C$。

<a id="def.observableRowSpace"></a>

### §3.6 可观测行空间

[`Q1.ControlTheory.Observability.observableRowSpace`](../lean/Q1/ControlTheory/Observability/Definitions.lean#L20)

令 $\mathcal O_C$ 为 $CA^i$ 在 $0\le i<n$ 时所有行的张成空间。

<a id="observer.extension"></a>

### §3.7 指定空间的同一见证

[`Q1.Observer.Model.exists_validRowBlock_of_functionalObservable`](../lean/Q1/Observer/Model/Proofs/Observability.lean#L12) · [命题](../lean/Q1/Observer/Model/Statements.lean#L62)

若 $n\ge1$ 且 $\operatorname{row}L_0\subseteq\mathcal O_C$，存在同一实自由块 $R$，恰有 $n_0-\operatorname{rank}L_0$ 行，使 $[L_0;R]$ 张成 $\mathcal O_C$ 且同时满足两条秩条件。

**证明思路**　在实域补齐缺少的基方向。复化后的空间 $V$ 对右乘 $A$ 封闭，故代数条件成立。对每个频率令 $N=V(\lambda I-A)+\operatorname{row}[CA;C]\subseteq V$。由 $uA=\lambda u-u(\lambda I-A)$ 知 $NA\subseteq N$。因 $N$ 包含输出行，得 $V\subseteq N$，故谱条件也成立。

<a id="observer.free"></a>

### §3.7 自由行数

[`Q1.Observer.Model.exists_feasibleFree_of_functionalObservable`](../lean/Q1/Observer/Model/Proofs/Observability.lean#L29) · [命题](../lean/Q1/Observer/Model/Statements.lean#L77)

若 $n\ge1$ 且功能可观测，则 $n_0-\operatorname{rank}L_0$ 个自由行可行。

**证明思路**　取可观测空间扩充见证，保留两条秩等式。

<a id="observer.full"></a>

### §3.7 满行秩特例

[`Q1.Foundations.fullRankExtension`](../lean/Q1/Foundations/Bridges.lean#L50) · [命题](../lean/Q1/Foundations/Interfaces.lean#L30)

若 $n\ge1$、功能可观测且固定块满行秩，则 $n_0$ 行可行。

**证明思路**　代入 $\operatorname{rank}L_0=r_0$ 并化简总行数。

<a id="observer.total"></a>

### §3.7 总行数

[`Q1.Observer.Model.exists_feasible_of_functionalObservable`](../lean/Q1/Observer/Model/Proofs/Observability.lean#L43) · [命题](../lean/Q1/Observer/Model/Statements.lean#L89)

若 $n\ge1$ 且功能可观测，则总行数 $r_0+n_0-\operatorname{rank}L_0$ 可行。

**证明思路**　由子空间包含知固定块秩不超过 $n_0$，消去自然数截断后使用自由行见证。

<a id="order.bound"></a>

### §3.8 阶的上界

[`Q1.Observer.Model.ord_le_rowCount`](../lean/Q1/Observer/Model/Proofs/Observability.lean#L57) · [命题](../lean/Q1/Observer/Model/Statements.lean#L101)

任何 $q$ 行实矩阵的阶不超过 $q$。

**证明思路**　用矩阵秩的行数上界。

<a id="order.equality"></a>

### §3.8 等号条件

[`Q1.Observer.Model.ord_eq_rowCount_iff`](../lean/Q1/Observer/Model/Proofs/Observability.lean#L70) · [命题](../lean/Q1/Observer/Model/Statements.lean#L112)

$q$ 行实矩阵的阶为 $q$ 当且仅当它满行秩。

**证明思路**　展开阶的定义。

<a id="control.invariant"></a>

### §4.7 右作用不变性

[`Q1.ControlTheory.Observability.observableRowSpace_invariant`](../lean/Q1/ControlTheory/Observability/Invariance.lean#L130) · [命题](../lean/Q1/ControlTheory/Observability/Statements.lean#L11)

任意域上 $\mathcal O_C A\subseteq\mathcal O_C$。

**证明思路**　把前 $n$ 个幂次的行张成空间识别为 $V_n$，右乘的像包含于 $V_{n+1}=V_n$。

<a id="control.stable"></a>

### §4.7 滤过稳定

[`Q1.ControlTheory.Observability.obsStage_stable`](../lean/Q1/ControlTheory/Observability/Invariance.lean#L43) · [命题](../lean/Q1/ControlTheory/Observability/Statements.lean#L6)

任意域上 $V_n=V_{n+1}$。

**证明思路**　滤过递增，连续两层相等时由递推永远稳定，否则前 $n$ 次严格增长已达到环境维数。

<a id="result-01-01-02"></a>

## 01.01.02

<a id="def.bitsCommonDen"></a>

### §3.1 公共分母编码总位长

[`Q1.Complexity.InputEncoding.bitsCommonDen`](../lean/Q1/Complexity/InputEncoding/Definitions.lean#L103)

取整数分母和整数矩阵所有元素的位长之和，空族取零。

<a id="def.bitsFamily"></a>

### §3.1 有限矩阵族总位长

[`Q1.Complexity.InputEncoding.bitsFamily`](../lean/Q1/Complexity/InputEncoding/Definitions.lean#L85)

取各有理矩阵中全部既约分子和分母的位长之和，空族取零。

<a id="def.bitsInt"></a>

### §3.1 整数位长

[`Q1.Complexity.InputEncoding.bitsInt`](../lean/Q1/Complexity/InputEncoding/Definitions.lean#L23)

取绝对值的二进制位长，零的位长约定为零。

<a id="def.bitsMatrix"></a>

### §3.1 有理矩阵总位长

[`Q1.Complexity.InputEncoding.bitsMatrix`](../lean/Q1/Complexity/InputEncoding/Definitions.lean#L51)

取各元素的既约分子和分母的位长之和，空族取零。

<a id="def.bitsMatrixInt"></a>

### §3.1 整数矩阵总位长

[`Q1.Complexity.InputEncoding.bitsMatrixInt`](../lean/Q1/Complexity/InputEncoding/Definitions.lean#L68)

取全部整数元素的位长之和，空族取零。

<a id="def.bitsPoly"></a>

### §3.1 有理多项式总位长

[`Q1.Complexity.InputEncoding.bitsPoly`](../lean/Q1/Complexity/InputEncoding/Definitions.lean#L119)

取非零系数的既约分子和分母的位长之和，空族取零。

<a id="def.bitsPolyInt"></a>

### §3.1 整系数多项式总位长

[`Q1.Complexity.InputEncoding.bitsPolyInt`](../lean/Q1/Complexity/InputEncoding/Definitions.lean#L135)

取非零整数系数的位长之和，空族取零。

<a id="def.bitsRat"></a>

### §3.1 有理数位长

[`Q1.Complexity.InputEncoding.bitsRat`](../lean/Q1/Complexity/InputEncoding/Definitions.lean#L37)

既约分子绝对值与正分母的二进制位长之和。

<a id="def.maxBitsCommonDen"></a>

### §3.2 公共分母编码最大分量位长

[`Q1.Complexity.InputEncoding.BitsCommonDen`](../lean/Q1/Complexity/InputEncoding/Definitions.lean#L111)

取整数分母和整数矩阵所有元素的位长的最大值，空族取零。

<a id="def.maxBitsFamily"></a>

### §3.2 有限矩阵族最大分量位长

[`Q1.Complexity.InputEncoding.BitsFamily`](../lean/Q1/Complexity/InputEncoding/Definitions.lean#L94)

取各有理矩阵中全部既约分子和分母的位长的最大值，空族取零。

<a id="def.maxBitsInt"></a>

### §3.2 整数最大分量

[`Q1.Complexity.InputEncoding.BitsInt`](../lean/Q1/Complexity/InputEncoding/Definitions.lean#L30)

整数仅有一个分量，其最大位长即整数位长。

<a id="def.maxBitsMatrix"></a>

### §3.2 有理矩阵最大分量位长

[`Q1.Complexity.InputEncoding.BitsMatrix`](../lean/Q1/Complexity/InputEncoding/Definitions.lean#L59)

取各元素的既约分子和分母的位长的最大值，空族取零。

<a id="def.maxBitsMatrixInt"></a>

### §3.2 整数矩阵最大分量位长

[`Q1.Complexity.InputEncoding.BitsMatrixInt`](../lean/Q1/Complexity/InputEncoding/Definitions.lean#L76)

取全部整数元素的位长的最大值，空族取零。

<a id="def.maxBitsPoly"></a>

### §3.2 有理多项式最大分量位长

[`Q1.Complexity.InputEncoding.BitsPoly`](../lean/Q1/Complexity/InputEncoding/Definitions.lean#L127)

取非零系数的既约分子和分母的位长的最大值，空族取零。

<a id="def.maxBitsPolyInt"></a>

### §3.2 整系数多项式最大分量位长

[`Q1.Complexity.InputEncoding.BitsPolyInt`](../lean/Q1/Complexity/InputEncoding/Definitions.lean#L143)

取非零整数系数的位长的最大值，空族取零。

<a id="def.maxBitsRat"></a>

### §3.2 有理数最大分量

[`Q1.Complexity.InputEncoding.BitsRat`](../lean/Q1/Complexity/InputEncoding/Definitions.lean#L44)

取既约分子绝对值和正分母位长的较大者。

<a id="def.inputBits"></a>

### §3.3 输入总位长

[`Q1.Complexity.InputEncoding.inputBits`](../lean/Q1/Complexity/InputEncoding/Definitions.lean#L151)

$\mathcal L$ 为有理矩阵 $A,C,L_0$ 全部元素的位长之和。

<a id="def.inputMaxBits"></a>

### §3.3 输入最大位长

[`Q1.Complexity.InputEncoding.inputMaxBits`](../lean/Q1/Complexity/InputEncoding/Definitions.lean#L160)

$B$ 为所有既约分子与分母位长的最大值，空族取零。

<a id="bits.denominator"></a>

### §3.4 公共分母

[`Q1.Complexity.InputEncoding.BitsCommonDen_le_bitsCommonDen`](../lean/Q1/Complexity/InputEncoding/Proofs/Bounds.lean#L99) · [命题](../lean/Q1/Complexity/InputEncoding/Statements.lean#L70)

对整数矩阵与任意整数分母组成的编码对，最大分量位长 $\mathrm{Bits}$ 不超过总位长 $\mathrm{bits}$。

**证明思路**　矩阵的最大位长与分母位长都不超过二者的总位长，无需除法。

<a id="bits.family"></a>

### §3.4 有限族

[`Q1.Complexity.InputEncoding.BitsFamily_le_bitsFamily`](../lean/Q1/Complexity/InputEncoding/Proofs/Bounds.lean#L79) · [命题](../lean/Q1/Complexity/InputEncoding/Statements.lean#L58)

对有限同型有理矩阵族，最大分量位长 $\mathrm{Bits}$ 不超过总位长 $\mathrm{bits}$。

**证明思路**　对每个矩阵应用矩阵界，再对族取和。

<a id="bits.intMatrix"></a>

### §3.4 整数矩阵

[`Q1.Complexity.InputEncoding.BitsMatrixInt_le_bitsMatrixInt`](../lean/Q1/Complexity/InputEncoding/Proofs/Bounds.lean#L55) · [命题](../lean/Q1/Complexity/InputEncoding/Statements.lean#L47)

对有限整数矩阵，最大分量位长 $\mathrm{Bits}$ 不超过总位长 $\mathrm{bits}$。

**证明思路**　每个元素的位长都是非负总和中的一项。

<a id="bits.intPolynomial"></a>

### §3.4 整系数多项式

[`Q1.Complexity.InputEncoding.BitsPolyInt_le_bitsPolyInt`](../lean/Q1/Complexity/InputEncoding/Proofs/Bounds.lean#L132) · [命题](../lean/Q1/Complexity/InputEncoding/Statements.lean#L93)

对整系数多项式的非零系数族，最大分量位长 $\mathrm{Bits}$ 不超过总位长 $\mathrm{bits}$。

**证明思路**　每个支撑项都由非负总和控制，空支撑时最大值为零。

<a id="bits.integer"></a>

### §3.4 整数

[`Q1.Complexity.InputEncoding.BitsInt_le_bitsInt`](../lean/Q1/Complexity/InputEncoding/Proofs/Bounds.lean#L8) · [命题](../lean/Q1/Complexity/InputEncoding/Statements.lean#L14)

对整数，最大分量位长 $\mathrm{Bits}$ 不超过总位长 $\mathrm{bits}$。

**证明思路**　两种位长按定义相等。

<a id="bits.matrix"></a>

### §3.4 有理矩阵

[`Q1.Complexity.InputEncoding.BitsMatrix_le_bitsMatrix`](../lean/Q1/Complexity/InputEncoding/Proofs/Bounds.lean#L30) · [命题](../lean/Q1/Complexity/InputEncoding/Statements.lean#L36)

对有限有理矩阵，最大分量位长 $\mathrm{Bits}$ 不超过总位长 $\mathrm{bits}$。

**证明思路**　逐项使用有理数界，再将单项放入全矩阵求和。

<a id="bits.polynomial"></a>

### §3.4 有理多项式

[`Q1.Complexity.InputEncoding.BitsPoly_le_bitsPoly`](../lean/Q1/Complexity/InputEncoding/Proofs/Bounds.lean#L115) · [命题](../lean/Q1/Complexity/InputEncoding/Statements.lean#L82)

对有理多项式的非零系数族，最大分量位长 $\mathrm{Bits}$ 不超过总位长 $\mathrm{bits}$。

**证明思路**　在有限支撑上逐项使用有理数界，再比较上确界与求和。

<a id="bits.rational"></a>

### §3.4 有理数

[`Q1.Complexity.InputEncoding.BitsRat_le_bitsRat`](../lean/Q1/Complexity/InputEncoding/Proofs/Bounds.lean#L18) · [命题](../lean/Q1/Complexity/InputEncoding/Statements.lean#L25)

对既约有理数，最大分量位长 $\mathrm{Bits}$ 不超过总位长 $\mathrm{bits}$。

**证明思路**　分子和分母位长非负，最大值不超过和。

<a id="bits.summary"></a>

### §3.4 四类汇总

[`Q1.Complexity.InputEncoding.maxBits_le_sumBits`](../lean/Q1/Complexity/InputEncoding/Proofs/Bounds.lean#L150) · [命题](../lean/Q1/Complexity/InputEncoding/Statements.lean#L104)

有理矩阵、整数矩阵、公共分母编码对及有理多项式同时满足最大分量位长不超过总位长。

**证明思路**　分别取四个对象的位长界并作合取。

<a id="bits.scale"></a>

### §3.5 输入尺度

[`Q1.Complexity.InputEncoding.inputScaleBounds`](../lean/Q1/Complexity/InputEncoding/Proofs/InputScale.lean#L10) · [命题](../lean/Q1/Complexity/InputEncoding/Statements.lean#L119)

对有理输入，若 $n\ge1$，则 $n\le n^2\le\mathcal L$ 且 $B\le\mathcal L\le2(n^2+pn+r_0n)B$。

**证明思路**　每个正分母至少一位，系统矩阵贡献平方项。每个元素的分子与分母各至多贡献最大位长，按元素数求和。

<a id="def.CostModel"></a>

### §3.6 整数运算成本

[`Q1.Complexity.InputEncoding.CostModel`](../lean/Q1/Complexity/InputEncoding/Definitions.lean#L185)

为整数加、减、乘、带余除法各指定一个以两个输入位长为参数的自然数函数。

<a id="def.schoolbookScale"></a>

### §3.6 基本运算尺度

[`Q1.Complexity.InputEncoding.schoolbookScale`](../lean/Q1/Complexity/InputEncoding/Definitions.lean#L195)

位长 $a,b$ 的加减取尺度 $a+b$，乘除取 $ab$。这是尺度约定，具体机器复杂度须另证。

<a id="result-01-02-01"></a>

## 01.02.01

<a id="def.RowSlotModel"></a>

### §3.1 规定行模型

[`Q1.Observer.RowSlots.RowSlotModel`](../lean/Q1/Observer/RowSlots/Definitions.lean#L29)

在给定 $q$ 下记录自由块与其有效性证明。即使自然数减法截断，$q<r_0$ 时该类型也为空。

<a id="def.RowSlotFamily"></a>

### §3.2 行槽族

[`Q1.Observer.RowSlots.RowSlotFamily`](../lean/Q1/Observer/RowSlots/Definitions.lean#L39)

允许集 $Q$ 为有界窗口或 $[r_0,\infty)\cap\mathbb N$。允许考察的行数无需可行。

<a id="result-01-02-02"></a>

## 01.02.02

<a id="def.DEC"></a>

### §3.1 行数判定

[`Q1.Observer.Optimization.DEC`](../lean/Q1/Observer/Optimization/Definitions.lean#L28)

$\mathrm{DEC}(q)$ 表示总行数 $q$ 可行。

<a id="def.MINDEC"></a>

### §3.2 最小判定值

[`Q1.Observer.Optimization.MINDEC`](../lean/Q1/Observer/Optimization/Definitions.lean#L36)

$\mathrm{MINDEC}=q_{\min}$，取值于带顶自然数。

<a id="def.OPT"></a>

### §3.3 最小阶

[`Q1.Observer.Optimization.OPT`](../lean/Q1/Observer/Optimization/Definitions.lean#L44)

在全部有效设计上最小化阶，空集取 $+\infty$。

<a id="def.FIND"></a>

### §3.4 规定行解集

[`Q1.Observer.Optimization.FIND`](../lean/Q1/Observer/Optimization/Definitions.lean#L52)

$\mathrm{FIND}(q)$ 收集所有在总行数 $q$ 下有效的自由块。

<a id="def.FIND_min"></a>

### §3.5 最优设计

[`Q1.Observer.Optimization.FIND_min`](../lean/Q1/Observer/Optimization/Definitions.lean#L61)

自由块有效且堆叠矩阵的阶达到 $\mathrm{OPT}$。

<a id="def.MINFIND"></a>

### §3.6 原问题的成功条件

[`Q1.Observer.Optimization.MINFIND`](../lean/Q1/Observer/Optimization/Definitions.lean#L70)

存在一对 $(q,R)$ 使设计有效且阶最小。完整输出另以可选值区分无解。

<a id="slot.optimum"></a>

### §3.7 最小阶与最小行数

[`Q1.Observer.Optimization.OPT_eq_MINDEC`](../lean/Q1/Observer/Optimization/Proofs/Equivalence.lean#L13) · [命题](../lean/Q1/Observer/Optimization/Statements.lean#L16)

若 $L_0$ 满行秩，则 $\mathrm{OPT}=\mathrm{MINDEC}$，包括无解情形。

**证明思路**　任意可行设计可保留固定块并压至其阶，反向用阶不超过行数。两个集合同时为空。

<a id="slot.select"></a>

### §3.7 按秩增量选取原自由行

[`Q1.Observer.Optimization.select_validRows`](../lean/Q1/Observer/Optimization/Selection.lean#L12) · [命题](../lean/Q1/Observer/Optimization/Statements.lean#L47)

若 $R$ 有效，令 $d=\operatorname{rank}[L_0;R]-\operatorname{rank}L_0$。存在从 $d$ 个下标到原自由行下标的单射，取出的行保持堆叠行空间和有效性。

**证明思路**　在模去固定行空间的商空间中从原自由行的像选基，沿下标取回代表元，再用行空间替换。零维时取空族。

<a id="slot.answer"></a>

### §3.8 规定行输出规格

[`Q1.Foundations.slotAnswer`](../lean/Q1/Foundations/Bridges.lean#L58) · [命题](../lean/Q1/Foundations/Interfaces.lean#L46)

固定块满行秩时存在符合输出关系的结果，成功返回的自由块满足最优设计规格。

**证明思路**　按最优值是否为顶分支。无解取失败，有限时在最小行数处取见证。

<a id="slot.finite"></a>

### §3.8 有限最优值

[`Q1.Observer.Optimization.OPT_FIND_correct`](../lean/Q1/Observer/Optimization/Proofs/Equivalence.lean#L78) · [命题](../lean/Q1/Observer/Optimization/Statements.lean#L28)

若固定块满行秩且 $\mathrm{OPT}=q<\infty$，则每个 $q$ 行可行设计均最优，并且存在最优设计。

**证明思路**　最小可行行数为 $q$ 且可达。任意见证的阶介于最优值与行数之间。

<a id="slot.infinite"></a>

### §3.8 无穷最优值

[`Q1.Observer.Optimization.OPT_FIND_correct_top`](../lean/Q1/Observer/Optimization/Proofs/Equivalence.lean#L141) · [命题](../lean/Q1/Observer/Optimization/Statements.lean#L41)

若固定块满行秩且 $\mathrm{OPT}=+\infty$，则不存在任何有效的 $(q,R)$。

**证明思路**　若有见证，其有限阶给出最优值的有限上界，矛盾。

<a id="result-01-02-03"></a>

## 01.02.03

<a id="search.zero"></a>

### §3.1 无自由行

[`Q1.Algorithm.BinarySearch.DEC_zeroFree`](../lean/Q1/Algorithm/BinarySearch/Proofs/Monotonicity.lean#L13) · [命题](../lean/Q1/Algorithm/BinarySearch/Statements.lean#L17)

$\mathrm{DEC}(r_0)$ 当且仅当固定块本身同时满足两条秩条件。

**证明思路**　空自由块不改变行空间，反向直接附加空块。

<a id="search.successor"></a>

### §3.2 增加一行

[`Q1.Algorithm.BinarySearch.DEC_succ`](../lean/Q1/Algorithm/BinarySearch/Proofs/Monotonicity.lean#L53) · [命题](../lean/Q1/Algorithm/BinarySearch/Statements.lean#L29)

若 $q\ge r_0$ 且 $\mathrm{DEC}(q)$，则 $\mathrm{DEC}(q+1)$。

**证明思路**　在原自由块末尾补一行零，保持行空间。

<a id="search.saturation"></a>

### §3.3 饱和性

[`Q1.Algorithm.BinarySearch.DEC_saturation`](../lean/Q1/Algorithm/BinarySearch/Proofs/Monotonicity.lean#L71) · [命题](../lean/Q1/Algorithm/BinarySearch/Statements.lean#L41)

若 $q_0\ge r_0$ 可行，则每个 $q\ge q_0$ 可行。

**证明思路**　对行数差归纳，逐步补零行。

<a id="search.minimum"></a>

### §3.4 上射线起点

[`Q1.Algorithm.BinarySearch.slot_feasibleSet_eq_upperRay_qMin`](../lean/Q1/Algorithm/BinarySearch/Proofs/Monotonicity.lean#L112) · [命题](../lean/Q1/Algorithm/BinarySearch/Statements.lean#L65)

若可行集非空，则 $q_{\min}$ 是首个可行自然数在带顶自然数中的像，可行集是从该数开始的上射线。

**证明思路**　展开带顶最小值的非空分支，并代入上射线表示。

<a id="search.ray"></a>

### §3.4 上射线

[`Q1.Algorithm.BinarySearch.slot_feasibleSet_eq_upperRay`](../lean/Q1/Algorithm/BinarySearch/Proofs/Monotonicity.lean#L87) · [命题](../lean/Q1/Algorithm/BinarySearch/Statements.lean#L53)

若存在可行行数，则可行集恰为从第一个可行自然数起的上射线。

**证明思路**　由自然数良序取最小见证，向上封闭给出反向包含。

<a id="def.binarySearchMINDEC"></a>

### §3.5 行数搜索

[`Q1.Algorithm.BinarySearch.binarySearchMINDEC`](../lean/Q1/Algorithm/BinarySearch/Definitions.lean#L71)

以判定器为输入，返回窗口二分的可选行数与调用次数。

<a id="def.boundedBinarySearch"></a>

### §3.5 有界二分

[`Q1.Algorithm.BinarySearch.boundedBinarySearch`](../lean/Q1/Algorithm/BinarySearch/Definitions.lean#L63)

空窗直接失败，否则先测试右端点，再用 $\lceil\log_2(b-a+1)\rceil$ 步预算二分，同时记录判定次数。

<a id="def.integerSearch"></a>

### §3.5 整数窗口

[`Q1.Foundations.integerSearch`](../lean/Q1/Foundations/Interfaces.lean#L10)

先排除 $b<a$，否则把两个整数端点截断至自然数后搜索。

<a id="search.bisection"></a>

### §3.5 一般二分与调用界

[`Q1.Algorithm.BinarySearch.boundedBinarySearch_spec`](../lean/Q1/Algorithm/BinarySearch/Proofs/BinarySearch.lean#L11) · [命题](../lean/Q1/Algorithm/BinarySearch/Statements.lean#L85)

对单调布尔谓词与自然数窗口 $[a,b]$，二分无结果当且仅当窗内无真值，否则返回首个真值位置，调用次数至多 $1+\lceil\log_2(\max(b-a,0)+1)\rceil$。

**证明思路**　空窗直接结束，右端为假时由单调性排除整窗。否则保留含首个真值的半区，每步区间长度至多为原长一半向上取整。

<a id="search.integer"></a>

### §3.5 整数窗口与调用界

[`Q1.Foundations.integerSearch_correct`](../lean/Q1/Foundations/Bridges.lean#L10) · [命题](../lean/Q1/Foundations/Interfaces.lean#L17)

对整数 $r_0\le a$、任意整数 $b$ 和正确判定器，返回窗内最小可行自然数，空解集恰返回空，调用至多 $1+\operatorname{clog}_2(\max(b-a+1,0))$ 次，约定零的上取整对数为零。

**证明思路**　先排除倒置窗口，其余情形两个端点非负，转换为自然数保持次序和区间长度。

<a id="search.oracle"></a>

### §3.5 规定行判定器

[`Q1.Algorithm.BinarySearch.binarySearchMINDEC_spec`](../lean/Q1/Algorithm/BinarySearch/Proofs/BinarySearch.lean#L33) · [命题](../lean/Q1/Algorithm/BinarySearch/Statements.lean#L102)

若 $r_0\le a$ 且判定器恰判定可行性，则自然数窗口 $[a,b]$ 内返回最小可行行数，无解恰返回空，调用次数至多 $1+\lceil\log_2(\max(b-a,0)+1)\rceil$。

**证明思路**　可行性蕴含行数下界，补零给出单调性。代入一般二分规格。

<a id="result-01-03-01"></a>

## 01.03.01

<a id="def.ZeroFreeModel"></a>

### §3.1 零自由行

[`Q1.Observer.Variants.ZeroFreeModel`](../lean/Q1/Observer/Variants/Definitions.lean#L51)

自由块有零行，按普通模型检验固定行。

<a id="def.fullFreeData"></a>

### §3.2 全自由数据

[`Q1.Observer.Variants.fullFreeData`](../lean/Q1/Observer/Variants/Definitions.lean#L111)

给定 $A,C$，取零行固定块，允许所有设计行自由选择。

<a id="variants.empty"></a>

### §3.3 零行可行

[`Q1.Observer.Variants.fullFree_rankZero`](../lean/Q1/Observer/Variants/Proofs/FullFree.lean#L13) · [命题](../lean/Q1/Observer/Variants/Statements.lean#L16)

无固定行时，满秩模型允许零个自由行。

**证明思路**　空块秩为零，两条秩等式均化为相同尾块的秩。

<a id="variants.zero"></a>

### §3.3 全自由最小值

[`Q1.Foundations.freeMinimum`](../lean/Q1/Foundations/Bridges.lean#L39) · [命题](../lean/Q1/Foundations/Interfaces.lean#L26)

无固定行时普通模型和满秩模型的最小行数都为零。

**证明思路**　零行见证在两种模型中均可行，零是自然数下界。

<a id="def.RowFullRankModel"></a>

### §3.4 行满秩模型

[`Q1.Observer.Variants.RowFullRankModel`](../lean/Q1/Observer/Variants/Definitions.lean#L60)

有效设计另满足 $\operatorname{rank}[L_0;R]=r_0+r$。

<a id="variants.full"></a>

### §3.5 满行秩必要条件

[`Q1.Observer.Variants.rowFullRank_necessary`](../lean/Q1/Observer/Variants/Proofs/Necessary.lean#L13) · [命题](../lean/Q1/Observer/Variants/Statements.lean#L36)

满秩模型可行蕴含 $\operatorname{rank}L_0=r_0$ 且 $q\le n$。

**证明思路**　自由块至多贡献 $q-r_0$ 维，整体秩又不超过列数。

<a id="def.OutputIndependentModel"></a>

### §3.6 输出独立模型

[`Q1.Observer.Variants.OutputIndependentModel`](../lean/Q1/Observer/Variants/Definitions.lean#L69)

有效设计另满足 $\operatorname{rank}[C;L_0;R]=\operatorname{rank}C+r_0+r$。

<a id="variants.io"></a>

### §3.7 输出独立必要条件

[`Q1.Observer.Variants.outputIndependent_necessary`](../lean/Q1/Observer/Variants/Proofs/Necessary.lean#L39) · [命题](../lean/Q1/Observer/Variants/Statements.lean#L48)

输出独立可行蕴含 $\operatorname{rank}L_0=r_0$、$\operatorname{rank}[C;L_0]=\operatorname{rank}C+r_0$、$q\le n-\operatorname{rank}C$ 且 $\operatorname{rank}L=q$。

**证明思路**　比较堆叠秩与分块秩之和，再用自由块的行数和环境维数作上界。

<a id="variants.independent"></a>

### §3.8 输出满秩时的加强条件

[`Q1.Observer.Variants.outputIndependent_necessary_of_rankC`](../lean/Q1/Observer/Variants/Proofs/Necessary.lean#L86) · [命题](../lean/Q1/Observer/Variants/Statements.lean#L63)

若 $C$ 满行秩且输出独立设计可行，则 $L_0,L$ 均满行秩，$\operatorname{rank}[C;L_0]=p+r_0$，$q\le n-p$，且固定行与输出行空间交为零。

**证明思路**　代入输出秩，按子空间和与交的维数公式得交空间维数为零。

<a id="def.FeasibleModel"></a>

### §3.9 模型自由行判定

[`Q1.Observer.Variants.FeasibleModel`](../lean/Q1/Observer/Variants/Definitions.lean#L78)

存在具有给定自由行数的有效模型设计。

<a id="def.Mod"></a>

### §3.9 模型上标

[`Q1.Observer.Variants.Mod`](../lean/Q1/Observer/Variants/Definitions.lean#L28)

模型上标集为 $\{\mathrm{slot},\mathrm{full},\mathrm{io}\}$。

<a id="def.ModelFIND"></a>

### §3.9 模型可行集

[`Q1.Observer.Variants.ModelFIND`](../lean/Q1/Observer/Variants/Definitions.lean#L94)

给定 $q$，取所有使 $q\ge r_0$ 且在模型下有效的 $q-r_0$ 行块。

<a id="def.ModelFeasible"></a>

### §3.9 模型总行数判定

[`Q1.Observer.Variants.ModelFeasible`](../lean/Q1/Observer/Variants/Definitions.lean#L86)

总行数至少为固定行数，且差值是可行自由行数。

<a id="def.ModelValid"></a>

### §3.9 三种模型

[`Q1.Observer.Variants.ModelValid`](../lean/Q1/Observer/Variants/Definitions.lean#L35)

普通模型要求有效。满秩模型另要求 $\operatorname{rank}L=q$，输出独立模型要求有效且 $\operatorname{rank}[C;L]=\operatorname{rank}C+q$，其中 $q=r_0+r$。

<a id="result-01-03-02"></a>

## 01.03.02

<a id="reduction.inclusion"></a>

### §3.1 可行集包含

[`Q1.Observer.Reductions.feasibleSet_inclusion`](../lean/Q1/Observer/Reductions/Proofs/Equivalence.lean#L24) · [命题](../lean/Q1/Observer/Reductions/Statements.lean#L26)

每个总行数下，输出独立解集包含于满秩解集，后者包含于普通解集。

**证明思路**　堆叠秩达到输出秩与总行数之和迫使设计满行秩，再忘去附加秩条件。

<a id="def.Accept"></a>

### §3.2 可接受解

[`Q1.Observer.Reductions.Accept`](../lean/Q1/Observer/Reductions/Definitions.lean#L118)

自由块在模型 $\mu$ 下有效，且其行数达到最小自由行数。

<a id="def.FreeMin"></a>

### §3.2 最小自由行数

[`Q1.Observer.Reductions.FreeMin`](../lean/Q1/Observer/Reductions/Definitions.lean#L110)

对模型可行自由行数取带顶最小值，空集取顶。

<a id="def.ModelReduction"></a>

### §3.2 解归约

[`Q1.Observer.Reductions.ModelReduction`](../lean/Q1/Observer/Reductions/Definitions.lean#L47)

实例映射保持可接受解集非空的充要性，恢复映射把每个目标可接受解送回源可接受解。

<a id="def.PolyModelReduction"></a>

### §3.2 多项式归约

[`Q1.Observer.Reductions.PolyModelReduction`](../lean/Q1/Observer/Reductions/Definitions.lean#L371)

为实例变换和打包后的解恢复提供指定编码上的多项式时间机器证书，并满足解归约条件。

<a id="def.ratAccept"></a>

### §3.2 有理候选

[`Q1.Observer.Reductions.ratAccept`](../lean/Q1/Observer/Reductions/Definitions.lean#L198)

将有理实例和有理自由块嵌入实数后检查可接受性。最小值仍在实模型中计算。

<a id="rational.stack"></a>

### §3.3 有理输出独立双向

[`Q1.Observer.Reductions.rat_io_equiv_full_poly`](../lean/Q1/Observer/Reductions/Proofs/Complexity.lean#L27) · [命题](../lean/Q1/Observer/Reductions/Statements.lean#L84)

对每组固定维度，在$\operatorname{rank}C=p$ 下，有理输出独立实例与有理固定块扩为 $[L_0;C]$ 的满秩像实例之间有双向多项式时间归约。

**证明思路**　把有理候选嵌入实数后验证可接受性。正反向实例变换分别用复制编码首块和删除编码首块机器，打包解恢复用恒等机器。

<a id="reduction.stack"></a>

### §3.3 输出独立与堆叠满秩

[`Q1.Observer.Reductions.io_equiv_full`](../lean/Q1/Observer/Reductions/Proofs/Equivalence.lean#L71) · [命题](../lean/Q1/Observer/Reductions/Statements.lean#L38)

在$\operatorname{rank}C=p$ 下，输出独立实例与固定块扩为 $[L_0;C]$ 的满秩像实例之间存在双向可接受解归约。

**证明思路**　新增输出行及其右乘像被 $[CA;C]$ 吸收，扩充满秩恰等价于输出独立。逆向只对堆叠像删行，两个方向保留自由块及其最小行数。

<a id="uniform.stack"></a>

### §3.3 统一维度·IoToFullStack

[`Q1.Observer.Reductions.uniformIoToFullStack`](../lean/Q1/Observer/Reductions/Uniform.lean#L8) · [命题](../lean/Q1/Observer/Reductions/UniformStatements.lean#L42)

在$\operatorname{rank}C=p$ 所限定的有理实例族上，从输出独立实例到固定块扩为 $[L_0;C]$ 的满秩像实例有一组统一的多项式时间归约证书，覆盖全部维度。

**证明思路**　在维度与实例的依赖和上逐纤维转移可接受性。实例编码使用同一台复制编码首块机器，解编码和自由块尺寸不变，恢复用统一恒等机器。

<a id="uniform.unstack"></a>

### §3.3 统一维度·FullStackToIO

[`Q1.Observer.Reductions.uniformFullStackToIO`](../lean/Q1/Observer/Reductions/Uniform.lean#L26) · [命题](../lean/Q1/Observer/Reductions/UniformStatements.lean#L46)

在$\operatorname{rank}C=p$ 所限定的有理实例族上，从固定块扩为 $[L_0;C]$ 的满秩像实例到输出独立实例有一组统一的多项式时间归约证书，覆盖全部维度。

**证明思路**　在维度与实例的依赖和上逐纤维转移可接受性。实例编码使用同一台删除编码首块机器，解编码和自由块尺寸不变，恢复用统一恒等机器。

<a id="rational.slot"></a>

### §3.4 有理满秩双向

[`Q1.Observer.Reductions.rat_full_equiv_slot_poly`](../lean/Q1/Observer/Reductions/Proofs/Complexity.lean#L55) · [命题](../lean/Q1/Observer/Reductions/Statements.lean#L111)

对每组固定维度，在$\operatorname{rank}L_0=r_0$ 下，有理满秩实例与有理同数据的普通实例之间有双向多项式时间归约。

**证明思路**　把有理候选嵌入实数后验证可接受性。正反向实例变换分别用恒等和恒等机器，打包解恢复用恒等机器。

<a id="reduction.slot"></a>

### §3.4 满秩与规定行

[`Q1.Observer.Reductions.full_equiv_slot`](../lean/Q1/Observer/Reductions/Proofs/Equivalence.lean#L126) · [命题](../lean/Q1/Observer/Reductions/Statements.lean#L53)

在$\operatorname{rank}L_0=r_0$ 下，满秩实例与同数据的普通实例之间存在双向可接受解归约。

**证明思路**　忘去满秩条件保留有效性。反向在最小行数处，若秩不足则可选行压缩，矛盾，两个方向保留自由块及其最小行数。

<a id="uniform.relax"></a>

### §3.4 统一维度·FullToSlot

[`Q1.Observer.Reductions.uniformFullToSlot`](../lean/Q1/Observer/Reductions/Uniform.lean#L44) · [命题](../lean/Q1/Observer/Reductions/UniformStatements.lean#L50)

在$\operatorname{rank}L_0=r_0$ 所限定的有理实例族上，从满秩实例到同数据的普通实例有一组统一的多项式时间归约证书，覆盖全部维度。

**证明思路**　在维度与实例的依赖和上逐纤维转移可接受性。实例编码使用同一台恒等机器，解编码和自由块尺寸不变，恢复用统一恒等机器。

<a id="uniform.restore"></a>

### §3.4 统一维度·SlotToFull

[`Q1.Observer.Reductions.uniformSlotToFull`](../lean/Q1/Observer/Reductions/Uniform.lean#L59) · [命题](../lean/Q1/Observer/Reductions/UniformStatements.lean#L54)

在$\operatorname{rank}L_0=r_0$ 所限定的有理实例族上，从同数据的普通实例到满秩实例有一组统一的多项式时间归约证书，覆盖全部维度。

**证明思路**　在维度与实例的依赖和上逐纤维转移可接受性。实例编码使用同一台恒等机器，解编码和自由块尺寸不变，恢复用统一恒等机器。

<a id="rational.compose"></a>

### §3.5 有理规定行双向

[`Q1.Observer.Reductions.rat_onlySlotNeeded_poly`](../lean/Q1/Observer/Reductions/Proofs/Complexity.lean#L83) · [命题](../lean/Q1/Observer/Reductions/Statements.lean#L138)

对每组固定维度，在$\operatorname{rank}C=p,\ \operatorname{rank}L_0=r_0,\ \operatorname{rank}[C;L_0]=p+r_0$ 下，有理输出独立实例与有理固定块扩为 $[L_0;C]$ 的普通像实例之间有双向多项式时间归约。

**证明思路**　把有理候选嵌入实数后验证可接受性。正反向实例变换分别用复制编码首块和删除编码首块机器，打包解恢复用恒等机器。

<a id="reduction.compose"></a>

### §3.5 仅需规定行

[`Q1.Observer.Reductions.onlySlotNeeded`](../lean/Q1/Observer/Reductions/Proofs/Equivalence.lean#L153) · [命题](../lean/Q1/Observer/Reductions/Statements.lean#L68)

在$\operatorname{rank}C=p,\ \operatorname{rank}L_0=r_0,\ \operatorname{rank}[C;L_0]=p+r_0$ 下，输出独立实例与固定块扩为 $[L_0;C]$ 的普通像实例之间存在双向可接受解归约。

**证明思路**　先堆叠输出，联合秩假设确保新固定块满行秩，再在最小行数处消去满秩约束，两个方向保留自由块及其最小行数。

<a id="uniform.compose"></a>

### §3.5 统一维度·OnlySlotToStack

[`Q1.Observer.Reductions.uniformOnlySlotToStack`](../lean/Q1/Observer/Reductions/Uniform.lean#L74) · [命题](../lean/Q1/Observer/Reductions/UniformStatements.lean#L58)

在$\operatorname{rank}C=p,\ \operatorname{rank}L_0=r_0,\ \operatorname{rank}[C;L_0]=p+r_0$ 所限定的有理实例族上，从输出独立实例到固定块扩为 $[L_0;C]$ 的普通像实例有一组统一的多项式时间归约证书，覆盖全部维度。

**证明思路**　在维度与实例的依赖和上逐纤维转移可接受性。实例编码使用同一台复制编码首块机器，解编码和自由块尺寸不变，恢复用统一恒等机器。

<a id="uniform.inverse"></a>

### §3.5 统一维度·SlotStackToOnly

[`Q1.Observer.Reductions.uniformSlotStackToOnly`](../lean/Q1/Observer/Reductions/Uniform.lean#L92) · [命题](../lean/Q1/Observer/Reductions/UniformStatements.lean#L62)

在$\operatorname{rank}C=p,\ \operatorname{rank}L_0=r_0,\ \operatorname{rank}[C;L_0]=p+r_0$ 所限定的有理实例族上，从固定块扩为 $[L_0;C]$ 的普通像实例到输出独立实例有一组统一的多项式时间归约证书，覆盖全部维度。

**证明思路**　在维度与实例的依赖和上逐纤维转移可接受性。实例编码使用同一台删除编码首块机器，解编码和自由块尺寸不变，恢复用统一恒等机器。

<a id="result-01-03-03"></a>

## 01.03.03

<a id="def.backEnd"></a>

### §3.1 后端恢复

[`Q1.Observer.Lifting.backEnd`](../lean/Q1/Observer/Lifting/Definitions.lean#L51)

将总行数减去偏移，依照 $(q-r_0-\delta)=(q-\delta)-r_0$ 重标自由块，保留各项。

<a id="def.backEndQ"></a>

### §3.1 行数恢复

[`Q1.Observer.Lifting.backEndQ`](../lean/Q1/Observer/Lifting/Definitions.lean#L43)

目标行数减去模型偏移，使用自然数截断减法。

<a id="def.delta"></a>

### §3.1 行数偏移

[`Q1.Observer.Lifting.delta`](../lean/Q1/Observer/Lifting/Definitions.lean#L33)

输出独立模型的偏移为 $p$，其余为零。

<a id="def.frontEnd"></a>

### §3.1 前端变换

[`Q1.Observer.Lifting.frontEnd`](../lean/Q1/Observer/Lifting/Definitions.lean#L64)

输出独立模型将固定块换成 $[L_0;C]$，其余保留原实例。

<a id="def.DEC_mu"></a>

### §3.2 模型判定

[`Q1.Observer.Lifting.DEC_mu`](../lean/Q1/Observer/Lifting/Definitions.lean#L76)

判断给定总行数下是否存在模型可行设计。

<a id="def.FIND_mu_fixed"></a>

### §3.2 模型固定行数解集

[`Q1.Observer.Lifting.FIND_mu_fixed`](../lean/Q1/Observer/Lifting/Definitions.lean#L84)

返回总行数 $q$ 的模型可行自由块集合。

<a id="def.FIND_min_mu"></a>

### §3.3 模型最优构造

[`Q1.Observer.Lifting.FIND_min_mu`](../lean/Q1/Observer/Lifting/Definitions.lean#L116)

总行数不小于固定行数，设计在指定模型下有效且其阶等于该模型最优值。

<a id="def.MINDEC_mu"></a>

### §3.3 模型最小行数

[`Q1.Observer.Lifting.MINDEC_mu`](../lean/Q1/Observer/Lifting/Definitions.lean#L93)

对模型 $\mu$ 可行的总行数取最小值 $m_\mu$，空集取顶。

<a id="def.OPT_mu"></a>

### §3.3 模型最小阶

[`Q1.Observer.Lifting.OPT_mu`](../lean/Q1/Observer/Lifting/Definitions.lean#L107)

对模型 $\mu$ 可行的阶取最小值 $o_\mu$，空集取顶。

<a id="def.CorrectAnswer"></a>

### §3.4 输出关系

[`Q1.Foundations.CorrectAnswer`](../lean/Q1/Foundations/Interfaces.lean#L37)

失败要求最优值为顶且处处无解，成功要求返回有效的 $(q,R)$ 且最优值为 $q$。

<a id="def.MINFIND_mu"></a>

### §3.4 模型原问题的成功条件

[`Q1.Observer.Lifting.MINFIND_mu`](../lean/Q1/Observer/Lifting/Definitions.lean#L126)

存在总行数和相应自由块，满足该模型的最优构造关系。

<a id="lift.front"></a>

### §3.5 最优阶前端

[`Q1.Observer.Lifting.OPT_mu_frontEnd`](../lean/Q1/Observer/Lifting/Proofs/ModelLift.lean#L143) · [命题](../lean/Q1/Observer/Lifting/Statements.lean#L79)

若 $\operatorname{rank}C=p,\ \operatorname{rank}L_0=r_0,\ \operatorname{rank}[C;L_0]=p+r_0$，则对任意模型 $\mu$ 有 $\mathrm{OPT}(\Phi_\mu)=o_\mu+\delta_\mu$。

**证明思路**　按三种模型分类，分别使用恒等、满秩约束消去和输出堆叠。源和目标的固定块均满行秩，将行数等式换为阶等式。

<a id="lift.full"></a>

### §3.5 满秩前端

[`Q1.Observer.Lifting.MINDEC_mu_frontEnd_full`](../lean/Q1/Observer/Lifting/Proofs/ModelLift.lean#L92) · [命题](../lean/Q1/Observer/Lifting/Statements.lean#L54)

固定块满行秩时，$\mu=\mathrm{full}$ 时 $q_{\min}(\Phi_\mu)=m_\mu+\delta_\mu$，顶值保持。

**证明思路**　最小行数处普通见证均满行秩，反向忘去约束，空解集对应空解集。

<a id="lift.io"></a>

### §3.5 独立前端

[`Q1.Observer.Lifting.MINDEC_mu_frontEnd_io`](../lean/Q1/Observer/Lifting/Proofs/ModelLift.lean#L108) · [命题](../lean/Q1/Observer/Lifting/Statements.lean#L66)

若 $\operatorname{rank}C=p,\ \operatorname{rank}L_0=r_0,\ \operatorname{rank}[C;L_0]=p+r_0$，则$\mu=\mathrm{io}$ 时 $q_{\min}(\Phi_\mu)=m_\mu+\delta_\mu$，顶值保持。

**证明思路**　输出堆叠保持最小自由行数，固定行数增加 $p$，扩充固定块满秩，空解集对应空解集。

<a id="lift.minimum"></a>

### §3.5 原生最小行数

[`Q1.Observer.Lifting.MINDEC_mu_frontEnd`](../lean/Q1/Observer/Lifting/Proofs/ModelLift.lean#L33) · [命题](../lean/Q1/Observer/Lifting/Statements.lean#L30)

若 $\operatorname{rank}C=p,\ \operatorname{rank}L_0=r_0,\ \operatorname{rank}[C;L_0]=p+r_0$，则对任意模型 $\mu$ 有 $q_{\min}(\Phi_\mu)=m_\mu+\delta_\mu$，顶值保持。

**证明思路**　按三种模型分类，分别使用恒等、满秩约束消去和输出堆叠，空解集对应空解集。

<a id="lift.optFull"></a>

### §3.5 满秩最优阶

[`Q1.Observer.Lifting.OPT_mu_frontEnd_full`](../lean/Q1/Observer/Lifting/Proofs/ModelLift.lean#L195) · [命题](../lean/Q1/Observer/Lifting/Statements.lean#L104)

固定块满行秩时，$\mu=\mathrm{full}$ 时 $\mathrm{OPT}(\Phi_\mu)=o_\mu+\delta_\mu$。

**证明思路**　最小行数处普通见证均满行秩，反向忘去约束。源和目标的固定块均满行秩，将行数等式换为阶等式。

<a id="lift.optIO"></a>

### §3.5 独立最优阶

[`Q1.Observer.Lifting.OPT_mu_frontEnd_io`](../lean/Q1/Observer/Lifting/Proofs/ModelLift.lean#L217) · [命题](../lean/Q1/Observer/Lifting/Statements.lean#L116)

若 $\operatorname{rank}C=p,\ \operatorname{rank}L_0=r_0,\ \operatorname{rank}[C;L_0]=p+r_0$，则$\mu=\mathrm{io}$ 时 $\mathrm{OPT}(\Phi_\mu)=o_\mu+\delta_\mu$。

**证明思路**　输出堆叠保持最小自由行数，固定行数增加 $p$，扩充固定块满秩。源和目标的固定块均满行秩，将行数等式换为阶等式。

<a id="lift.optSlot"></a>

### §3.5 规定行最优阶

[`Q1.Observer.Lifting.OPT_mu_frontEnd_slot`](../lean/Q1/Observer/Lifting/Proofs/ModelLift.lean#L173) · [命题](../lean/Q1/Observer/Lifting/Statements.lean#L92)

固定块满行秩时，$\mu=\mathrm{slot}$ 时 $\mathrm{OPT}(\Phi_\mu)=o_\mu+\delta_\mu$。

**证明思路**　前端为恒等，偏移为零。源和目标的固定块均满行秩，将行数等式换为阶等式。

<a id="lift.optimum"></a>

### §3.5 模型最优阶

[`Q1.Observer.Lifting.OPT_mu_eq_MINDEC_mu`](../lean/Q1/Observer/Lifting/Proofs/ModelLift.lean#L15) · [命题](../lean/Q1/Observer/Lifting/Statements.lean#L18)

固定块满行秩时，三种模型均满足 $o_\mu=m_\mu$。

**证明思路**　普通模型用选行压缩，其余模型每个见证均满行秩，故阶与行数集合相同。

<a id="lift.slot"></a>

### §3.5 规定行前端

[`Q1.Observer.Lifting.MINDEC_mu_frontEnd_slot`](../lean/Q1/Observer/Lifting/Proofs/ModelLift.lean#L77) · [命题](../lean/Q1/Observer/Lifting/Statements.lean#L43)

$\mu=\mathrm{slot}$ 时 $q_{\min}(\Phi_\mu)=m_\mu+\delta_\mu$，顶值保持。

**证明思路**　前端为恒等，偏移为零，空解集对应空解集。

<a id="lift.answer"></a>

### §3.6 模型输出规格

[`Q1.Foundations.modelAnswer`](../lean/Q1/Foundations/Bridges.lean#L86) · [命题](../lean/Q1/Foundations/Interfaces.lean#L51)

若固定块满行秩，则每种模型都有符合输出关系的结果，成功时返回该模型的最优设计。

**证明思路**　按最优值分类，有限时取最小行数处的解，顶值时用处处无解的结论。

<a id="lift.correct"></a>

### §3.6 模型构造提升

[`Q1.Observer.Lifting.OPT_FIND_mu_correct`](../lean/Q1/Observer/Lifting/Proofs/ModelLift.lean#L242) · [命题](../lean/Q1/Observer/Lifting/Statements.lean#L129)

固定块满行秩时，对任意模型，若 $o_\mu=q<\infty$ 则 $q$ 行解存在且每个解最优、阶为 $q$。若 $o_\mu=+\infty$ 则处处无解。

**证明思路**　将最优阶换成最小行数。有限时取达到最小值的见证，用阶上下界夹出等号。顶值时任何见证都会给出有限上界。
