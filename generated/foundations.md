# Section 01 · 从数学规格到证明

[蓝图](../blueprint/Foundations.md) · [类型与公理检查](../lean/Q1/Audit/Foundations.lean)

下表只记录映射。编译和公理检查由独立构建执行。

<a id="result-01-01-01"></a>

### 01.01.01 系统与可行性

[定义](../lean/Q1/Observer/Model/Definitions.lean)

- <a id="observer.algebraicLift"></a>§3.2 代数条件换域 · [命题](../lean/Q1/Observer/Model/Statements.lean#L15) · [证明](../lean/Q1/Observer/Model/Proofs/ComplexRank.lean#L10) · `rankConditionA_iff_complex`
- <a id="observer.spectralLift"></a>§3.2 谱条件换域 · [命题](../lean/Q1/Observer/Model/Statements.lean#L30) · [证明](../lean/Q1/Observer/Model/Proofs/ComplexRank.lean#L23) · `rankConditionB_iff_complex`
- <a id="control.stable"></a>§4.7 滤过稳定 · [命题](../lean/Q1/ControlTheory/Observability/Statements.lean#L6) · [证明](../lean/Q1/ControlTheory/Observability/Invariance.lean#L42) · `obsStage_stable`
- <a id="control.invariant"></a>§4.7 右作用不变性 · [命题](../lean/Q1/ControlTheory/Observability/Statements.lean#L11) · [证明](../lean/Q1/ControlTheory/Observability/Invariance.lean#L124) · `observableRowSpace_invariant` · 依赖 [control.stable](#control.stable)
- <a id="observer.extension"></a>§3.7 指定空间的同一见证 · [命题](../lean/Q1/Observer/Model/Statements.lean#L52) · [证明](../lean/Q1/Observer/Model/Proofs/Observability.lean#L12) · `exists_validRowBlock_of_functionalObservable` · 依赖 [control.invariant](#control.invariant)
- <a id="observer.free"></a>§3.7 自由行数 · [命题](../lean/Q1/Observer/Model/Statements.lean#L67) · [证明](../lean/Q1/Observer/Model/Proofs/Observability.lean#L24) · `exists_feasibleFree_of_functionalObservable` · 依赖 [observer.extension](#observer.extension)
- <a id="observer.total"></a>§3.7 总行数 · [命题](../lean/Q1/Observer/Model/Statements.lean#L79) · [证明](../lean/Q1/Observer/Model/Proofs/Observability.lean#L33) · `exists_feasible_of_functionalObservable` · 依赖 [observer.free](#observer.free)
- <a id="order.bound"></a>§3.8 阶的上界 · [命题](../lean/Q1/Observer/Model/Statements.lean#L91) · [证明](../lean/Q1/Observer/Model/Proofs/Observability.lean#L42) · `ord_le_rowCount`
- <a id="order.equality"></a>§3.8 等号条件 · [命题](../lean/Q1/Observer/Model/Statements.lean#L102) · [证明](../lean/Q1/Observer/Model/Proofs/Observability.lean#L50) · `ord_eq_rowCount_iff`
- <a id="observer.full"></a>§3.7 满行秩特例 · [命题](../lean/Q1/Foundations/Interfaces.lean#L25) · [证明](../lean/Q1/Foundations/Bridges.lean#L39) · `fullRankExtension` · 依赖 [observer.total](#observer.total)

<a id="result-01-01-02"></a>

### 01.01.02 输入位长

[定义](../lean/Q1/Complexity/InputEncoding/Definitions.lean)

- <a id="bits.integer"></a>§3.4 整数 · [命题](../lean/Q1/Complexity/InputEncoding/Statements.lean#L14) · [证明](../lean/Q1/Complexity/InputEncoding/Proofs/Bounds.lean#L7) · `BitsInt_le_bitsInt`
- <a id="bits.rational"></a>§3.4 有理数 · [命题](../lean/Q1/Complexity/InputEncoding/Statements.lean#L25) · [证明](../lean/Q1/Complexity/InputEncoding/Proofs/Bounds.lean#L12) · `BitsRat_le_bitsRat`
- <a id="bits.matrix"></a>§3.4 有理矩阵 · [命题](../lean/Q1/Complexity/InputEncoding/Statements.lean#L36) · [证明](../lean/Q1/Complexity/InputEncoding/Proofs/Bounds.lean#L19) · `BitsMatrix_le_bitsMatrix`
- <a id="bits.intMatrix"></a>§3.4 整数矩阵 · [命题](../lean/Q1/Complexity/InputEncoding/Statements.lean#L47) · [证明](../lean/Q1/Complexity/InputEncoding/Proofs/Bounds.lean#L39) · `BitsMatrixInt_le_bitsMatrixInt`
- <a id="bits.family"></a>§3.4 有限族 · [命题](../lean/Q1/Complexity/InputEncoding/Statements.lean#L58) · [证明](../lean/Q1/Complexity/InputEncoding/Proofs/Bounds.lean#L58) · `BitsFamily_le_bitsFamily`
- <a id="bits.denominator"></a>§3.4 公共分母 · [命题](../lean/Q1/Complexity/InputEncoding/Statements.lean#L70) · [证明](../lean/Q1/Complexity/InputEncoding/Proofs/Bounds.lean#L73) · `BitsCommonDen_le_bitsCommonDen`
- <a id="bits.polynomial"></a>§3.4 有理多项式 · [命题](../lean/Q1/Complexity/InputEncoding/Statements.lean#L82) · [证明](../lean/Q1/Complexity/InputEncoding/Proofs/Bounds.lean#L84) · `BitsPoly_le_bitsPoly`
- <a id="bits.intPolynomial"></a>§3.4 整系数多项式 · [命题](../lean/Q1/Complexity/InputEncoding/Statements.lean#L93) · [证明](../lean/Q1/Complexity/InputEncoding/Proofs/Bounds.lean#L96) · `BitsPolyInt_le_bitsPolyInt`
- <a id="bits.summary"></a>§3.4 四类汇总 · [命题](../lean/Q1/Complexity/InputEncoding/Statements.lean#L104) · [证明](../lean/Q1/Complexity/InputEncoding/Proofs/Bounds.lean#L109) · `maxBits_le_sumBits`
- <a id="bits.scale"></a>§3.5 输入尺度 · [命题](../lean/Q1/Complexity/InputEncoding/Statements.lean#L119) · [证明](../lean/Q1/Complexity/InputEncoding/Proofs/InputScale.lean#L9) · `inputScaleBounds`

<a id="result-01-02-01"></a>

### 01.02.01 规定行与行槽

[定义](../lean/Q1/Observer/RowSlots/Definitions.lean)

<a id="result-01-02-02"></a>

### 01.02.02 判定、优化与构造

[定义](../lean/Q1/Observer/Optimization/Definitions.lean)

- <a id="slot.optimum"></a>§3.7 最小阶与最小行数 · [命题](../lean/Q1/Observer/Optimization/Statements.lean#L16) · [证明](../lean/Q1/Observer/Optimization/Proofs/Equivalence.lean#L13) · `OPT_eq_MINDEC`
- <a id="slot.finite"></a>§3.8 有限最优值 · [命题](../lean/Q1/Observer/Optimization/Statements.lean#L28) · [证明](../lean/Q1/Observer/Optimization/Proofs/Equivalence.lean#L73) · `OPT_FIND_correct` · 依赖 [slot.optimum](#slot.optimum)
- <a id="slot.infinite"></a>§3.8 无穷最优值 · [命题](../lean/Q1/Observer/Optimization/Statements.lean#L41) · [证明](../lean/Q1/Observer/Optimization/Proofs/Equivalence.lean#L131) · `OPT_FIND_correct_top` · 依赖 [slot.optimum](#slot.optimum)
- <a id="slot.answer"></a>§3.8 规定行输出规格 · [命题](../lean/Q1/Foundations/Interfaces.lean#L37) · [证明](../lean/Q1/Foundations/Bridges.lean#L42) · `slotAnswer` · 依赖 [slot.finite](#slot.finite)、[slot.infinite](#slot.infinite)

<a id="result-01-02-03"></a>

### 01.02.03 单调性与窗口二分

[定义](../lean/Q1/Algorithm/BinarySearch/Definitions.lean)

- <a id="search.zero"></a>§3.1 无自由行 · [命题](../lean/Q1/Algorithm/BinarySearch/Statements.lean#L17) · [证明](../lean/Q1/Algorithm/BinarySearch/Proofs/Monotonicity.lean#L12) · `DEC_zeroFree`
- <a id="search.successor"></a>§3.2 增加一行 · [命题](../lean/Q1/Algorithm/BinarySearch/Statements.lean#L29) · [证明](../lean/Q1/Algorithm/BinarySearch/Proofs/Monotonicity.lean#L47) · `DEC_succ`
- <a id="search.saturation"></a>§3.3 饱和性 · [命题](../lean/Q1/Algorithm/BinarySearch/Statements.lean#L41) · [证明](../lean/Q1/Algorithm/BinarySearch/Proofs/Monotonicity.lean#L60) · `DEC_saturation`
- <a id="search.ray"></a>§3.4 上射线 · [命题](../lean/Q1/Algorithm/BinarySearch/Statements.lean#L53) · [证明](../lean/Q1/Algorithm/BinarySearch/Proofs/Monotonicity.lean#L71) · `slot_feasibleSet_eq_upperRay` · 依赖 [search.successor](#search.successor)
- <a id="search.minimum"></a>§3.4 上射线起点 · [命题](../lean/Q1/Algorithm/BinarySearch/Statements.lean#L65) · [证明](../lean/Q1/Algorithm/BinarySearch/Proofs/Monotonicity.lean#L91) · `slot_feasibleSet_eq_upperRay_qMin`
- <a id="search.bisection"></a>§3.5 一般二分与调用界 · [命题](../lean/Q1/Algorithm/BinarySearch/Statements.lean#L85) · [证明](../lean/Q1/Algorithm/BinarySearch/Proofs/BinarySearch.lean#L10) · `boundedBinarySearch_spec`
- <a id="search.oracle"></a>§3.5 规定行判定器 · [命题](../lean/Q1/Algorithm/BinarySearch/Statements.lean#L102) · [证明](../lean/Q1/Algorithm/BinarySearch/Proofs/BinarySearch.lean#L27) · `binarySearchMINDEC_spec` · 依赖 [search.bisection](#search.bisection)、[search.successor](#search.successor)
- <a id="search.integer"></a>§3.5 整数窗口与调用界 · [命题](../lean/Q1/Foundations/Interfaces.lean#L12) · [证明](../lean/Q1/Foundations/Bridges.lean#L9) · `integerSearch_correct` · 依赖 [search.oracle](#search.oracle)

<a id="result-01-03-01"></a>

### 01.03.01 目标模型

[定义](../lean/Q1/Observer/Variants/Definitions.lean)

- <a id="variants.empty"></a>§3.3 零行可行 · [命题](../lean/Q1/Observer/Variants/Statements.lean#L16) · [证明](../lean/Q1/Observer/Variants/Proofs/FullFree.lean#L12) · `fullFree_rankZero`
- <a id="variants.full"></a>§3.5 满行秩必要条件 · [命题](../lean/Q1/Observer/Variants/Statements.lean#L36) · [证明](../lean/Q1/Observer/Variants/Proofs/Necessary.lean#L12) · `rowFullRank_necessary`
- <a id="variants.io"></a>§3.7 输出独立必要条件 · [命题](../lean/Q1/Observer/Variants/Statements.lean#L48) · [证明](../lean/Q1/Observer/Variants/Proofs/Necessary.lean#L33) · `outputIndependent_necessary`
- <a id="variants.independent"></a>§3.8 输出满秩时的加强条件 · [命题](../lean/Q1/Observer/Variants/Statements.lean#L63) · [证明](../lean/Q1/Observer/Variants/Proofs/Necessary.lean#L75) · `outputIndependent_necessary_of_rankC`
- <a id="variants.zero"></a>§3.3 全自由最小值 · [命题](../lean/Q1/Foundations/Interfaces.lean#L21) · [证明](../lean/Q1/Foundations/Bridges.lean#L33) · `freeMinimum` · 依赖 [variants.empty](#variants.empty)

<a id="result-01-03-02"></a>

### 01.03.02 模型归约与统一性

[定义](../lean/Q1/Observer/Reductions/Definitions.lean)

- <a id="reduction.inclusion"></a>§3.1 可行集包含 · [命题](../lean/Q1/Observer/Reductions/Statements.lean#L26) · [证明](../lean/Q1/Observer/Reductions/Proofs/Equivalence.lean#L23) · `feasibleSet_inclusion`
- <a id="reduction.stack"></a>§3.3 输出独立与堆叠满秩 · [命题](../lean/Q1/Observer/Reductions/Statements.lean#L38) · [证明](../lean/Q1/Observer/Reductions/Proofs/Equivalence.lean#L65) · `io_equiv_full`
- <a id="reduction.slot"></a>§3.4 满秩与规定行 · [命题](../lean/Q1/Observer/Reductions/Statements.lean#L53) · [证明](../lean/Q1/Observer/Reductions/Proofs/Equivalence.lean#L115) · `full_equiv_slot`
- <a id="reduction.compose"></a>§3.5 仅需规定行 · [命题](../lean/Q1/Observer/Reductions/Statements.lean#L68) · [证明](../lean/Q1/Observer/Reductions/Proofs/Equivalence.lean#L137) · `onlySlotNeeded`
- <a id="rational.stack"></a>§3.3 有理输出独立双向 · [命题](../lean/Q1/Observer/Reductions/Statements.lean#L84) · [证明](../lean/Q1/Observer/Reductions/Proofs/Complexity.lean#L26) · `rat_io_equiv_full_poly`
- <a id="rational.slot"></a>§3.4 有理满秩双向 · [命题](../lean/Q1/Observer/Reductions/Statements.lean#L111) · [证明](../lean/Q1/Observer/Reductions/Proofs/Complexity.lean#L49) · `rat_full_equiv_slot_poly`
- <a id="rational.compose"></a>§3.5 有理规定行双向 · [命题](../lean/Q1/Observer/Reductions/Statements.lean#L138) · [证明](../lean/Q1/Observer/Reductions/Proofs/Complexity.lean#L72) · `rat_onlySlotNeeded_poly`
- <a id="uniform.stack"></a>§3.3 统一维度·IoToFullStack · [命题](../lean/Q1/Observer/Reductions/UniformStatements.lean#L42) · [证明](../lean/Q1/Observer/Reductions/Uniform.lean#L7) · `uniformIoToFullStack`
- <a id="uniform.unstack"></a>§3.3 统一维度·FullStackToIO · [命题](../lean/Q1/Observer/Reductions/UniformStatements.lean#L46) · [证明](../lean/Q1/Observer/Reductions/Uniform.lean#L20) · `uniformFullStackToIO`
- <a id="uniform.relax"></a>§3.4 统一维度·FullToSlot · [命题](../lean/Q1/Observer/Reductions/UniformStatements.lean#L50) · [证明](../lean/Q1/Observer/Reductions/Uniform.lean#L33) · `uniformFullToSlot`
- <a id="uniform.restore"></a>§3.4 统一维度·SlotToFull · [命题](../lean/Q1/Observer/Reductions/UniformStatements.lean#L54) · [证明](../lean/Q1/Observer/Reductions/Uniform.lean#L43) · `uniformSlotToFull`
- <a id="uniform.compose"></a>§3.5 统一维度·OnlySlotToStack · [命题](../lean/Q1/Observer/Reductions/UniformStatements.lean#L58) · [证明](../lean/Q1/Observer/Reductions/Uniform.lean#L53) · `uniformOnlySlotToStack`
- <a id="uniform.inverse"></a>§3.5 统一维度·SlotStackToOnly · [命题](../lean/Q1/Observer/Reductions/UniformStatements.lean#L62) · [证明](../lean/Q1/Observer/Reductions/Uniform.lean#L66) · `uniformSlotStackToOnly`

<a id="result-01-03-03"></a>

### 01.03.03 前后端与模型提升

[定义](../lean/Q1/Observer/Lifting/Definitions.lean)

- <a id="lift.optimum"></a>§3.5 模型最优阶 · [命题](../lean/Q1/Observer/Lifting/Statements.lean#L18) · [证明](../lean/Q1/Observer/Lifting/Proofs/ModelLift.lean#L14) · `OPT_mu_eq_MINDEC_mu`
- <a id="lift.minimum"></a>§3.5 原生最小行数 · [命题](../lean/Q1/Observer/Lifting/Statements.lean#L30) · [证明](../lean/Q1/Observer/Lifting/Proofs/ModelLift.lean#L27) · `MINDEC_mu_frontEnd`
- <a id="lift.slot"></a>§3.5 规定行前端 · [命题](../lean/Q1/Observer/Lifting/Statements.lean#L43) · [证明](../lean/Q1/Observer/Lifting/Proofs/ModelLift.lean#L66) · `MINDEC_mu_frontEnd_slot`
- <a id="lift.full"></a>§3.5 满秩前端 · [命题](../lean/Q1/Observer/Lifting/Statements.lean#L54) · [证明](../lean/Q1/Observer/Lifting/Proofs/ModelLift.lean#L76) · `MINDEC_mu_frontEnd_full`
- <a id="lift.io"></a>§3.5 独立前端 · [命题](../lean/Q1/Observer/Lifting/Statements.lean#L66) · [证明](../lean/Q1/Observer/Lifting/Proofs/ModelLift.lean#L87) · `MINDEC_mu_frontEnd_io`
- <a id="lift.front"></a>§3.5 最优阶前端 · [命题](../lean/Q1/Observer/Lifting/Statements.lean#L79) · [证明](../lean/Q1/Observer/Lifting/Proofs/ModelLift.lean#L117) · `OPT_mu_frontEnd` · 依赖 [lift.minimum](#lift.minimum)、[lift.optimum](#lift.optimum)
- <a id="lift.optSlot"></a>§3.5 规定行最优阶 · [命题](../lean/Q1/Observer/Lifting/Statements.lean#L92) · [证明](../lean/Q1/Observer/Lifting/Proofs/ModelLift.lean#L142) · `OPT_mu_frontEnd_slot`
- <a id="lift.optFull"></a>§3.5 满秩最优阶 · [命题](../lean/Q1/Observer/Lifting/Statements.lean#L104) · [证明](../lean/Q1/Observer/Lifting/Proofs/ModelLift.lean#L159) · `OPT_mu_frontEnd_full`
- <a id="lift.optIO"></a>§3.5 独立最优阶 · [命题](../lean/Q1/Observer/Lifting/Statements.lean#L116) · [证明](../lean/Q1/Observer/Lifting/Proofs/ModelLift.lean#L176) · `OPT_mu_frontEnd_io`
- <a id="lift.correct"></a>§3.6 模型构造提升 · [命题](../lean/Q1/Observer/Lifting/Statements.lean#L129) · [证明](../lean/Q1/Observer/Lifting/Proofs/ModelLift.lean#L196) · `OPT_FIND_mu_correct`
- <a id="lift.answer"></a>§3.6 模型输出规格 · [命题](../lean/Q1/Foundations/Interfaces.lean#L42) · [证明](../lean/Q1/Foundations/Bridges.lean#L65) · `modelAnswer` · 依赖 [lift.correct](#lift.correct)
