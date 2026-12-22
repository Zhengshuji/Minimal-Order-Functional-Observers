import Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.R01_03_02_ModelRelationsAndReductions.Definitions

/-!
01.03.02 的独立命题层：每个正文证明目标对应一个 `_statement` 类型。
证明文件中的 `example` 检查原定理能直接填入这些类型。
-/

namespace Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.ModelRelationsAndReductions

open Matrix
open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel
open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.InputEncoding
open Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.OtherModels
open Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.ProblemDecomposition
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Tools.Complexity
open Computability

/--
01.03.02.1 三种模型的可行集包含关系。

纸面：对任意 $q\ge r_0$，有 $\mathcal F_q^{\mathrm{io}}\subseteq\mathcal F_q^{\mathrm{full}}\subseteq\mathcal F_q^{\mathrm{slot}}$。
形式化约定：Lean 对任意自然数 $q$ 陈述；`ModelFIND μ D q` 的定义内含 $r_0\le q$，因此 $q<r_0$ 时三个集合均为空，包含关系自动成立。
覆盖：仅语义包含关系；不含复杂度。
-/
abbrev feasibleSet_inclusion_statement : Prop :=
  ∀ {n p r0 : ℕ} (D : SystemData n p r0) (q : ℕ),
    ModelFIND .io D q ⊆ ModelFIND .full D q ∧
        ModelFIND .full D q ⊆ ModelFIND .slot D q

/--
01.03.02.3 输出独立模型与扩充行满秩模型的语义等价。

纸面：假设 $\operatorname{rank}C=p$，则 $\mathsf{io}_{L_0}\equiv_p\mathsf{full}_{[L_0;C]}$。
形式化约定：本声明只给出 `ModelEquiv`（双向语义归约）；源实例类 `IOInstances` 含 $\operatorname{rank}C=p$，目标 `FullStackInstances` 表示固定行块为 $[L_0;C]$ 的像实例。多项式时间部分见 `rat_io_equiv_full_poly_statement`。
覆盖：语义归约、可接受集非空性与解映射相容；不含时间界，且不是统一的全部实例声明。
-/
abbrev io_equiv_full_statement : Prop :=
  ∀ {n p r0 : ℕ},
    ModelEquiv
        (fun I : IOInstances n p r0 => Candidate I.val)
        (fun J : FullStackInstances n p r0 => Candidate J.val)
        (fun I : IOInstances n p r0 => AcceptSet .io I.val)
        (fun J : FullStackInstances n p r0 => AcceptSet .full J.val)

/--
01.03.02.4 行满秩模型与规定行模型的语义等价。

纸面：假设 $\operatorname{rank}L_0=r_0$，则 $\mathsf{full}_{L_0}\equiv_p\mathsf{slot}_{L_0}$。
形式化约定：本声明只给出 `ModelEquiv`；实例类 `FullInstances` 含 $\operatorname{rank}L_0=r_0$。多项式时间部分见 `rat_full_equiv_slot_poly_statement`。
覆盖：仅语义等价；不含复杂度。
-/
abbrev full_equiv_slot_statement : Prop :=
  ∀ {n p r0 : ℕ},
    ModelEquiv
        (fun I : FullInstances n p r0 => Candidate I.val)
        (fun I : FullInstances n p r0 => Candidate I.val)
        (fun I : FullInstances n p r0 => AcceptSet .full I.val)
        (fun I : FullInstances n p r0 => AcceptSet .slot I.val)

/--
01.03.02.5 仅需考虑规定行模型（语义）。

纸面：假设 $\operatorname{rank}C=p$、$\operatorname{rank}L_0=r_0$、$\operatorname{rank}[C;L_0]=p+r_0$，则 $\mathsf{io}_{L_0}\equiv_p\mathsf{slot}_{[L_0;C]}$。
形式化约定：源实例类 `OnlySlotInstances` 包含三条秩条件；目标 `SlotStackInstances` 是固定行块 $[L_0;C]$ 的规定行模型实例。本声明只给 `ModelEquiv`；复杂度见 `rat_onlySlotNeeded_poly_statement`。
覆盖：仅语义等价；不含复杂度。
-/
abbrev onlySlotNeeded_statement : Prop :=
  ∀ {n p r0 : ℕ},
    ModelEquiv
        (fun I : OnlySlotInstances n p r0 => Candidate I.val)
        (fun J : SlotStackInstances n p r0 => Candidate J.val)
        (fun I : OnlySlotInstances n p r0 => AcceptSet .io I.val)
        (fun J : SlotStackInstances n p r0 => AcceptSet .slot J.val)

/--
01.03.02.3 输出独立模型与扩充行满秩模型的多项式时间等价（有理层）。

纸面：假设 $\operatorname{rank}C=p$，则 $\mathsf{io}_{L_0}\equiv_p\mathsf{full}_{[L_0;C]}$。
形式化约定：对每个固定的 $n,p,r_0$，存在双向 `PolyModelReduction`（语义归约加实例/解映射的 TM2 多项式时间证书），编码为 `encodeRatIOData`、`encodeRatFullData`；数据限制为有理 `RatSystemData`。
量词：`∀ n p r0, Nonempty (PolyModelReduction ...)`，即每个固定维度各自有机器与多项式；不是 `∃ M P, ∀ n p r0`。跨维度统一缺口见成果文档 §5 的 G1。
覆盖：固定维度的有理层复杂度；包含语义与双向 TM 证书；不包含统一维度证书。
-/
abbrev rat_io_equiv_full_poly_statement : Prop :=
  ∀ {n p r0 : ℕ},
    Nonempty (PolyModelReduction
        (fun _ : RatIOInstances n p r0 => RatCandidate n)
        (fun _ : RatFullStackInstances n p r0 => RatCandidate n)
        (fun I : RatIOInstances n p r0 => ratAcceptSet .io I.val)
        (fun J : RatFullStackInstances n p r0 => ratAcceptSet .full J.val)
        (fun I : RatIOInstances n p r0 => encodeRatIOData I.val)
        (fun J : RatFullStackInstances n p r0 => encodeRatFullData J.val)
        (fun _ => encodeRatCandidate) (fun _ => encodeRatCandidate)) ∧
      Nonempty (PolyModelReduction
        (fun _ : RatFullStackInstances n p r0 => RatCandidate n)
        (fun _ : RatIOInstances n p r0 => RatCandidate n)
        (fun J : RatFullStackInstances n p r0 => ratAcceptSet .full J.val)
        (fun I : RatIOInstances n p r0 => ratAcceptSet .io I.val)
        (fun J : RatFullStackInstances n p r0 => encodeRatFullData J.val)
        (fun I : RatIOInstances n p r0 => encodeRatIOData I.val)
        (fun _ => encodeRatCandidate) (fun _ => encodeRatCandidate))

/--
01.03.02.4 行满秩模型与规定行模型的多项式时间等价（有理层）。

纸面：假设 $\operatorname{rank}L_0=r_0$，则 $\mathsf{full}_{L_0}\equiv_p\mathsf{slot}_{L_0}$。
形式化约定：对每个固定的 $n,p,r_0$，存在双向 `PolyModelReduction`；两侧编码均为 `encodeRatIOData`，数据限制为有理 `RatSystemData`。
量词：`∀ n p r0, Nonempty (PolyModelReduction ...)`；每个固定维度各自有机器与多项式。跨维度统一缺口见成果文档 §5 的 G1。
覆盖：固定维度的有理层复杂度；不含统一维度证书。
-/
abbrev rat_full_equiv_slot_poly_statement : Prop :=
  ∀ {n p r0 : ℕ},
    Nonempty (PolyModelReduction
        (fun _ : RatFullInstances n p r0 => RatCandidate n)
        (fun _ : RatFullInstances n p r0 => RatCandidate n)
        (fun D : RatFullInstances n p r0 => ratAcceptSet .full D.val)
        (fun D : RatFullInstances n p r0 => ratAcceptSet .slot D.val)
        (fun D : RatFullInstances n p r0 => encodeRatIOData D.val)
        (fun D : RatFullInstances n p r0 => encodeRatIOData D.val)
        (fun _ => encodeRatCandidate) (fun _ => encodeRatCandidate)) ∧
      Nonempty (PolyModelReduction
        (fun _ : RatFullInstances n p r0 => RatCandidate n)
        (fun _ : RatFullInstances n p r0 => RatCandidate n)
        (fun D : RatFullInstances n p r0 => ratAcceptSet .slot D.val)
        (fun D : RatFullInstances n p r0 => ratAcceptSet .full D.val)
        (fun D : RatFullInstances n p r0 => encodeRatIOData D.val)
        (fun D : RatFullInstances n p r0 => encodeRatIOData D.val)
        (fun _ => encodeRatCandidate) (fun _ => encodeRatCandidate))

/--
01.03.02.5 仅需考虑规定行模型（有理层复杂度）。

纸面：假设 $\operatorname{rank}C=p$、$\operatorname{rank}L_0=r_0$、$\operatorname{rank}[C;L_0]=p+r_0$，则 $\mathsf{io}_{L_0}\equiv_p\mathsf{slot}_{[L_0;C]}$。
形式化约定：对每个固定的 $n,p,r_0$，存在双向 `PolyModelReduction`；实例类 `RatOnlySlotInstances` 包含三条秩条件，目标为 `RatSlotStackInstances`，编码为 `encodeRatIOData`/`encodeRatFullData`。
量词：`∀ n p r0, Nonempty (PolyModelReduction ...)`；每个固定维度各自有机器与多项式。跨维度统一缺口见成果文档 §5 的 G1。
覆盖：固定维度的有理层复杂度；不含统一维度证书。
-/
abbrev rat_onlySlotNeeded_poly_statement : Prop :=
  ∀ {n p r0 : ℕ},
    Nonempty (PolyModelReduction
        (fun _ : RatOnlySlotInstances n p r0 => RatCandidate n)
        (fun _ : RatSlotStackInstances n p r0 => RatCandidate n)
        (fun I : RatOnlySlotInstances n p r0 => ratAcceptSet .io I.val)
        (fun J : RatSlotStackInstances n p r0 => ratAcceptSet .slot J.val)
        (fun I : RatOnlySlotInstances n p r0 => encodeRatIOData I.val)
        (fun J : RatSlotStackInstances n p r0 => encodeRatFullData J.val)
        (fun _ => encodeRatCandidate) (fun _ => encodeRatCandidate)) ∧
      Nonempty (PolyModelReduction
        (fun _ : RatSlotStackInstances n p r0 => RatCandidate n)
        (fun _ : RatOnlySlotInstances n p r0 => RatCandidate n)
        (fun J : RatSlotStackInstances n p r0 => ratAcceptSet .slot J.val)
        (fun I : RatOnlySlotInstances n p r0 => ratAcceptSet .io I.val)
        (fun J : RatSlotStackInstances n p r0 => encodeRatFullData J.val)
        (fun I : RatOnlySlotInstances n p r0 => encodeRatIOData I.val)
        (fun _ => encodeRatCandidate) (fun _ => encodeRatCandidate))

end Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.ModelRelationsAndReductions
