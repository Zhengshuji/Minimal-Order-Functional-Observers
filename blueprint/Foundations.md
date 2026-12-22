# Section 01 数学蓝图

[逐条阅读命题和证明](../generated/foundations.md) · [独立验收与后续计划](../management/Foundations.md)

每行依次给出稳定 ID、Lean 全名、关键前置结论 ID 和正文位置。短横线表示未单列跨节点依赖。独立命题后缀为 _statement。正文编号只用于阅读定位。定义入口不计为已证明命题。下列依赖说明记录关键数学步骤，实际 import 闭包另由脚本检查。

<a id="result-01-01-01"></a>

### 01.01.01 系统与可行性

[正文](../docs/成果/01_问题定义及问题基本性质/01.01_原问题的描述/01.01.01_系统模型与可行设计.md) · 定义输入为实矩阵，谱频率取遍复数。见证须同时满足行空间和两条秩条件。先补行再复化，详见[可行扩充蓝图](Observer/ObservableExtension.md)。阶数结论对任意矩阵成立。

定义入口 Q1.Observer.Model.Definitions

- @observer.algebraicLift Q1.Observer.Model.rankConditionA_iff_complex - §3.2 代数条件换域
- @observer.spectralLift Q1.Observer.Model.rankConditionB_iff_complex - §3.2 谱条件换域
- @control.stable Q1.ControlTheory.Observability.obsStage_stable - §4.7 滤过稳定
- @control.invariant Q1.ControlTheory.Observability.observableRowSpace_invariant control.stable §4.7 右作用不变性
- @observer.extension Q1.Observer.Model.exists_validRowBlock_of_functionalObservable control.invariant §3.7 指定空间的同一见证
- @observer.free Q1.Observer.Model.exists_feasibleFree_of_functionalObservable observer.extension §3.7 自由行数
- @observer.total Q1.Observer.Model.exists_feasible_of_functionalObservable observer.free §3.7 总行数
- @order.bound Q1.Observer.Model.ord_le_rowCount - §3.8 阶的上界
- @order.equality Q1.Observer.Model.ord_eq_rowCount_iff - §3.8 等号条件
- @observer.full Q1.Foundations.fullRankExtension observer.total §3.7 满行秩特例

<a id="result-01-01-02"></a>

### 01.01.02 输入位长

[正文](../docs/成果/01_问题定义及问题基本性质/01.01_原问题的描述/01.01.02_输入编码与位长约定.md) · 按整数、有理数、矩阵、族、公共分母与多项式的编码分别证明最大分量受总位长控制，再汇总输入尺度。CostModel 只给运算成本参数，选定实现后还需独立证明其成本界。

定义入口 Q1.Complexity.InputEncoding.Definitions

- @bits.integer Q1.Complexity.InputEncoding.BitsInt_le_bitsInt - §3.4 整数
- @bits.rational Q1.Complexity.InputEncoding.BitsRat_le_bitsRat - §3.4 有理数
- @bits.matrix Q1.Complexity.InputEncoding.BitsMatrix_le_bitsMatrix - §3.4 有理矩阵
- @bits.intMatrix Q1.Complexity.InputEncoding.BitsMatrixInt_le_bitsMatrixInt - §3.4 整数矩阵
- @bits.family Q1.Complexity.InputEncoding.BitsFamily_le_bitsFamily - §3.4 有限族
- @bits.denominator Q1.Complexity.InputEncoding.BitsCommonDen_le_bitsCommonDen - §3.4 公共分母
- @bits.polynomial Q1.Complexity.InputEncoding.BitsPoly_le_bitsPoly - §3.4 有理多项式
- @bits.intPolynomial Q1.Complexity.InputEncoding.BitsPolyInt_le_bitsPolyInt - §3.4 整系数多项式
- @bits.summary Q1.Complexity.InputEncoding.maxBits_le_sumBits - §3.4 四类汇总
- @bits.scale Q1.Complexity.InputEncoding.inputScaleBounds - §3.5 输入尺度

<a id="result-01-02-01"></a>

### 01.02.01 规定行与行槽

[正文](../docs/成果/01_问题定义及问题基本性质/01.02_规定行模型与基础问题/01.02.01_规定行模型.md) · 纯定义。RowSlotModel 的 R 具有 q−r₀ 行，valid 包含 r₀≤q；RowSlotFamily 的 shape 允许闭区间或上射线。允许考察的行数与存在设计的行数分别管理。

定义入口 Q1.Observer.RowSlots.Definitions


<a id="result-01-02-02"></a>

### 01.02.02 判定、优化与构造

[正文](../docs/成果/01_问题定义及问题基本性质/01.02_规定行模型与基础问题/01.02.02_判定优化与构造问题.md) · 假设固定行满秩。证明最小行数等于最小阶需要将任意设计压至其秩，并且保留固定行。有限分支返回总行数与对应矩阵，无解分支排除所有可行块。输出关系不承诺可计算的实数选择器。

定义入口 Q1.Observer.Optimization.Definitions

- @slot.optimum Q1.Observer.Optimization.OPT_eq_MINDEC - §3.7 最小阶与最小行数
- @slot.finite Q1.Observer.Optimization.OPT_FIND_correct slot.optimum §3.8 有限最优值
- @slot.infinite Q1.Observer.Optimization.OPT_FIND_correct_top slot.optimum §3.8 无穷最优值
- @slot.answer Q1.Foundations.slotAnswer slot.finite,slot.infinite §3.8 规定行输出规格

<a id="result-01-02-03"></a>

### 01.02.03 单调性与窗口二分

[正文](../docs/成果/01_问题定义及问题基本性质/01.02_规定行模型与基础问题/01.02.03_行槽可行行数的单调性与二分优化.md) · 零行填充给出单调性，取独立行给出饱和性。二分依赖正确的 DEC 和向上封闭性。整数下界至少为 r₀；反向窗口应在取自然数前判空。搜索只保证窗口内最优。

定义入口 Q1.Algorithm.BinarySearch.Definitions

- @search.zero Q1.Algorithm.BinarySearch.DEC_zeroFree - §3.1 无自由行
- @search.successor Q1.Algorithm.BinarySearch.DEC_succ - §3.2 增加一行
- @search.saturation Q1.Algorithm.BinarySearch.DEC_saturation - §3.3 饱和性
- @search.ray Q1.Algorithm.BinarySearch.slot_feasibleSet_eq_upperRay search.successor §3.4 上射线
- @search.minimum Q1.Algorithm.BinarySearch.slot_feasibleSet_eq_upperRay_qMin - §3.4 上射线起点
- @search.bisection Q1.Algorithm.BinarySearch.boundedBinarySearch_spec - §3.5 一般二分与调用界
- @search.oracle Q1.Algorithm.BinarySearch.binarySearchMINDEC_spec search.bisection,search.successor §3.5 规定行判定器
- @search.integer Q1.Foundations.integerSearch_correct search.oracle §3.5 整数窗口与调用界

<a id="result-01-03-01"></a>

### 01.03.01 目标模型

[正文](../docs/成果/01_问题定义及问题基本性质/01.03_其他目标模型与归约/01.03.01_其他目标模型.md) · 全自由模型用空矩阵见证，再用自然数最小元得到零最优值。行满秩和输出独立的必要条件从堆叠矩阵的秩界推出，不把必要条件用作充分条件。

定义入口 Q1.Observer.Variants.Definitions

- @variants.empty Q1.Observer.Variants.fullFree_rankZero - §3.3 零行可行
- @variants.full Q1.Observer.Variants.rowFullRank_necessary - §3.5 满行秩必要条件
- @variants.io Q1.Observer.Variants.outputIndependent_necessary - §3.7 输出独立必要条件
- @variants.independent Q1.Observer.Variants.outputIndependent_necessary_of_rankC - §3.8 输出满秩时的加强条件
- @variants.zero Q1.Foundations.freeMinimum variants.empty §3.3 全自由最小值

<a id="result-01-03-02"></a>

### 01.03.02 模型归约与统一性

[正文](../docs/成果/01_问题定义及问题基本性质/01.03_其他目标模型与归约/01.03.02_模型关系与规约.md) · 先在实数层检查可接受集非空等价和解映射，再在有理层给出 TM2 证书。固定维度的逐族结论不能推出统一性。将维度放进依赖和后，复制或删除首块的机器不读维度参数，候选解保持不变。full 与 slot 之间使用恒等机器。

定义入口 Q1.Observer.Reductions.Definitions

- @reduction.inclusion Q1.Observer.Reductions.feasibleSet_inclusion - §3.1 可行集包含
- @reduction.stack Q1.Observer.Reductions.io_equiv_full - §3.3 输出独立与堆叠满秩
- @reduction.slot Q1.Observer.Reductions.full_equiv_slot - §3.4 满秩与规定行
- @reduction.compose Q1.Observer.Reductions.onlySlotNeeded - §3.5 仅需规定行
- @rational.stack Q1.Observer.Reductions.rat_io_equiv_full_poly - §3.3 有理输出独立双向
- @rational.slot Q1.Observer.Reductions.rat_full_equiv_slot_poly - §3.4 有理满秩双向
- @rational.compose Q1.Observer.Reductions.rat_onlySlotNeeded_poly - §3.5 有理规定行双向
- @uniform.stack Q1.Observer.Reductions.uniformIoToFullStack - §3.3 统一维度·IoToFullStack
- @uniform.unstack Q1.Observer.Reductions.uniformFullStackToIO - §3.3 统一维度·FullStackToIO
- @uniform.relax Q1.Observer.Reductions.uniformFullToSlot - §3.4 统一维度·FullToSlot
- @uniform.restore Q1.Observer.Reductions.uniformSlotToFull - §3.4 统一维度·SlotToFull
- @uniform.compose Q1.Observer.Reductions.uniformOnlySlotToStack - §3.5 统一维度·OnlySlotToStack
- @uniform.inverse Q1.Observer.Reductions.uniformSlotStackToOnly - §3.5 统一维度·SlotStackToOnly

<a id="result-01-03-03"></a>

### 01.03.03 前后端与模型提升

[正文](../docs/成果/01_问题定义及问题基本性质/01.03_其他目标模型与归约/01.03.03_模型问题的上标与前后端.md) · 分别核对 slot、full、io 的偏移量及无穷分支。最优阶等式和输出提升以固定行满秩为前提；较弱前提下已证的前端等式可以特化到正文实例。

定义入口 Q1.Observer.Lifting.Definitions

- @lift.optimum Q1.Observer.Lifting.OPT_mu_eq_MINDEC_mu - §3.5 模型最优阶
- @lift.minimum Q1.Observer.Lifting.MINDEC_mu_frontEnd - §3.5 原生最小行数
- @lift.slot Q1.Observer.Lifting.MINDEC_mu_frontEnd_slot - §3.5 规定行前端
- @lift.full Q1.Observer.Lifting.MINDEC_mu_frontEnd_full - §3.5 满秩前端
- @lift.io Q1.Observer.Lifting.MINDEC_mu_frontEnd_io - §3.5 独立前端
- @lift.front Q1.Observer.Lifting.OPT_mu_frontEnd lift.minimum,lift.optimum §3.5 最优阶前端
- @lift.optSlot Q1.Observer.Lifting.OPT_mu_frontEnd_slot - §3.5 规定行最优阶
- @lift.optFull Q1.Observer.Lifting.OPT_mu_frontEnd_full - §3.5 满秩最优阶
- @lift.optIO Q1.Observer.Lifting.OPT_mu_frontEnd_io - §3.5 独立最优阶
- @lift.correct Q1.Observer.Lifting.OPT_FIND_mu_correct - §3.6 模型构造提升
- @lift.answer Q1.Foundations.modelAnswer lift.correct §3.6 模型输出规格
