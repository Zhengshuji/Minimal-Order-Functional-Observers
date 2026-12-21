import Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.R01_03_02_ModelRelationsAndReductions.Accept
import Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.R01_03_02_ModelRelationsAndReductions.BitLength
import Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.R01_03_02_ModelRelationsAndReductions.Definitions

/-!
`Q1/Section01_ProblemDefinition/Subsection03_OtherModelsAndReductions/R01_03_02_ModelRelationsAndReductions/RationalModel.lean`

01.03.02 的有理计算层：实例限制为有理数据，候选解释解释为有理矩阵；
可行性仍通过逐项嵌入实数后的 `Accept` 定义。这里先给出实际实例映射
`ratIoToFullStack` / `ratFullStackToIO` 及其语义等价，为下一步的
有限字母表编码与多项式时间证书提供对象。
-/

namespace Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.ModelRelationsAndReductions

open Matrix
open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel
open Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.OtherModels

/-- 有理候选解：自由行数与自由行矩阵均在 `ℚ` 上。 -/
abbrev RatCandidate (n : ℕ) : Type :=
  Σ r : ℕ, Matrix (Fin r) (Fin n) ℚ

/-- 有理系统数据在模型 `μ` 下的可接受性（通过逐项嵌入实数）。 -/
def ratAccept {n p r0 : ℕ} (μ : Mod) (D : RatSystemData n p r0)
    (x : RatCandidate n) : Prop :=
  Accept μ D.toReal x.1 (x.2.map (fun q : ℚ => (q : ℝ)))

/-- 有理系统数据在模型 `μ` 下的可接受解集。 -/
def ratAcceptSet {n p r0 : ℕ} (μ : Mod) (D : RatSystemData n p r0) :
    Set (RatCandidate n) :=
  {x | ratAccept μ D x}

/-- 有理输出独立模型实例。 -/
abbrev RatIOInstances (n p r0 : ℕ) : Type :=
  {D : RatSystemData n p r0 // (D.toReal).C.rank = p}

/-- 有理固定行块 `[L₀;C]` 的扩张行满秩实例（有理层像）。 -/
abbrev RatFullStackInstances (n p r0 : ℕ) : Type :=
  {D : RatSystemData n p (r0 + p) //
    (D.toReal).C.rank = p ∧ D = ratStackData (ratUnstackData D)}

/-- 有理层的输出独立实例到 `[L₀;C]` 实例的映射。 -/
def ratIoToFullStack {n p r0 : ℕ} (I : RatIOInstances n p r0) :
    RatFullStackInstances n p r0 :=
  ⟨ratStackData I.val, I.2,
    congrArg ratStackData (ratUnstackData_stackData I.val).symm⟩

/-- 有理层的 `[L₀;C]` 实例删去 `C` 块，回到输出独立实例。 -/
def ratFullStackToIO {n p r0 : ℕ} (J : RatFullStackInstances n p r0) :
    RatIOInstances n p r0 :=
  ⟨ratUnstackData J.val, by
    rw [toReal_ratUnstackData]
    simpa [unstackData] using J.2.1⟩

@[simp] theorem ratIoToFullStack_val {n p r0 : ℕ} (I : RatIOInstances n p r0) :
    (ratIoToFullStack I).val = ratStackData I.val := rfl

@[simp] theorem ratFullStackToIO_val {n p r0 : ℕ} (J : RatFullStackInstances n p r0) :
    (ratFullStackToIO J).val = ratUnstackData J.val := rfl

/-- 有理输出独立接受性与有理行堆叠后的 full 接受性一致。 -/
theorem ratAccept_io_eq_full_stack {n p r0 : ℕ} (D : RatSystemData n p r0)
    (hC : (D.toReal).C.rank = p) (x : RatCandidate n) :
    ratAccept .io D x ↔ ratAccept .full (ratStackData D) x := by
  unfold ratAccept
  rw [toReal_ratStackData]
  exact accept_io_eq_full_stack D.toReal hC x.1
    (x.2.map (fun q : ℚ => (q : ℝ)))

/-- 有理 `[L₀;C]` 实例的 full 接受性与删去 `C` 块后的 io 接受性一致。 -/
theorem ratAccept_full_eq_io_unstack {n p r0 : ℕ}
    (J : RatFullStackInstances n p r0) (x : RatCandidate n) :
    ratAccept .full J.val x ↔ ratAccept .io (ratUnstackData J.val) x := by
  have hJ : J.val.toReal = stackData (ratUnstackData J.val).toReal := by
    conv_lhs => rw [J.2.2]
    exact toReal_ratStackData (ratUnstackData J.val)
  have hC : ((ratUnstackData J.val).toReal).C.rank = p := by
    rw [toReal_ratUnstackData]
    simpa [unstackData] using J.2.1
  unfold ratAccept
  rw [hJ]
  exact (accept_io_eq_full_stack (ratUnstackData J.val).toReal hC x.1
    (x.2.map (fun q : ℚ => (q : ℝ)))).symm

/-- 有理 io → full-stack 的语义归约（实例映射与恒等解映射）。 -/
def ratIoToFullStackReduction {n p r0 : ℕ} :
    ModelReduction
      (fun _ : RatIOInstances n p r0 => RatCandidate n)
      (fun _ : RatFullStackInstances n p r0 => RatCandidate n)
      (fun I : RatIOInstances n p r0 => ratAcceptSet .io I.val)
      (fun J : RatFullStackInstances n p r0 => ratAcceptSet .full J.val) where
  toInst := ratIoToFullStack
  toSol := fun _ x => x
  nonempty_iff := by
    intro I
    have hset : ratAcceptSet .full (ratStackData I.val) = ratAcceptSet .io I.val := by
      ext x
      exact (ratAccept_io_eq_full_stack I.val I.2 x).symm
    show (ratAcceptSet .full (ratStackData I.val)).Nonempty ↔
      (ratAcceptSet .io I.val).Nonempty
    rw [hset]
  maps_acceptable := by
    intro I x hx
    change x ∈ ratAcceptSet .full (ratStackData I.val) at hx
    exact (ratAccept_io_eq_full_stack I.val I.2 x).mpr hx

/-- 有理 full-stack → io 的语义归约（删去 `C` 块与恒等解映射）。 -/
def ratFullStackToIOReduction {n p r0 : ℕ} :
    ModelReduction
      (fun _ : RatFullStackInstances n p r0 => RatCandidate n)
      (fun _ : RatIOInstances n p r0 => RatCandidate n)
      (fun J : RatFullStackInstances n p r0 => ratAcceptSet .full J.val)
      (fun I : RatIOInstances n p r0 => ratAcceptSet .io I.val) where
  toInst := ratFullStackToIO
  toSol := fun _ x => x
  nonempty_iff := by
    intro J
    have hset : ratAcceptSet .full J.val =
        ratAcceptSet .io (ratUnstackData J.val) := by
      ext x
      exact ratAccept_full_eq_io_unstack J x
    show (ratAcceptSet .io (ratUnstackData J.val)).Nonempty ↔
      (ratAcceptSet .full J.val).Nonempty
    rw [← hset]
  maps_acceptable := by
    intro J x hx
    change x ∈ ratAcceptSet .io (ratUnstackData J.val) at hx
    exact (ratAccept_full_eq_io_unstack J x).mpr hx

/-- 有理层的 Claim 01.03.02.3 语义等价，使用真实的实例映射而非重参数化。 -/
theorem rat_io_equiv_full {n p r0 : ℕ} :
    ModelEquiv
      (fun _ : RatIOInstances n p r0 => RatCandidate n)
      (fun _ : RatFullStackInstances n p r0 => RatCandidate n)
      (fun I : RatIOInstances n p r0 => ratAcceptSet .io I.val)
      (fun J : RatFullStackInstances n p r0 => ratAcceptSet .full J.val) :=
  ⟨⟨ratIoToFullStackReduction⟩, ⟨ratFullStackToIOReduction⟩⟩

/-- 有理行满秩实例：`L₀` 在实数嵌入后行满秩。 -/
abbrev RatFullInstances (n p r0 : ℕ) : Type :=
  {D : RatSystemData n p r0 // (D.toReal).L0.rank = r0}

/-- 有理行满秩接受性与规定行接受性一致。 -/
theorem ratAccept_full_eq_slot {n p r0 : ℕ} (D : RatSystemData n p r0)
    (hL0 : (D.toReal).L0.rank = r0) (x : RatCandidate n) :
    ratAccept .full D x ↔ ratAccept .slot D x := by
  unfold ratAccept
  exact accept_full_eq_slot D.toReal hL0 x.1
    (x.2.map (fun q : ℚ => (q : ℝ)))

/-- 有理 full → slot 的语义归约。 -/
def ratFullToSlotReduction {n p r0 : ℕ} :
    ModelReduction
      (fun _ : RatFullInstances n p r0 => RatCandidate n)
      (fun _ : RatFullInstances n p r0 => RatCandidate n)
      (fun D : RatFullInstances n p r0 => ratAcceptSet .full D.val)
      (fun D : RatFullInstances n p r0 => ratAcceptSet .slot D.val) :=
  modelReduction_of_accept_eq (fun D => by
    ext x
    exact (ratAccept_full_eq_slot D.val D.2 x).symm)

/-- 有理 slot → full 的语义归约。 -/
def ratSlotToFullReduction {n p r0 : ℕ} :
    ModelReduction
      (fun _ : RatFullInstances n p r0 => RatCandidate n)
      (fun _ : RatFullInstances n p r0 => RatCandidate n)
      (fun D : RatFullInstances n p r0 => ratAcceptSet .slot D.val)
      (fun D : RatFullInstances n p r0 => ratAcceptSet .full D.val) :=
  modelReduction_of_accept_eq (fun D => by
    ext x
    exact ratAccept_full_eq_slot D.val D.2 x)

theorem rat_full_equiv_slot {n p r0 : ℕ} :
    ModelEquiv
      (fun _ : RatFullInstances n p r0 => RatCandidate n)
      (fun _ : RatFullInstances n p r0 => RatCandidate n)
      (fun D : RatFullInstances n p r0 => ratAcceptSet .full D.val)
      (fun D : RatFullInstances n p r0 => ratAcceptSet .slot D.val) :=
  ⟨⟨ratFullToSlotReduction⟩, ⟨ratSlotToFullReduction⟩⟩

/-- 有理仅需规定行实例类。 -/
abbrev RatOnlySlotInstances (n p r0 : ℕ) : Type :=
  {D : RatSystemData n p r0 //
    (D.toReal).C.rank = p ∧ (D.toReal).L0.rank = r0 ∧
      (Matrix.fromRows (D.toReal).C (D.toReal).L0).rank = p + r0}

/-- 有理仅需规定行实例的 `[L₀;C]` 像实例类。 -/
abbrev RatSlotStackInstances (n p r0 : ℕ) : Type :=
  {D : RatSystemData n p (r0 + p) //
    (D.toReal).C.rank = p ∧ D = ratStackData (ratUnstackData D) ∧
      (ratUnstackData D).toReal.L0.rank = r0 ∧
      (Matrix.fromRows (ratUnstackData D).toReal.C
        (ratUnstackData D).toReal.L0).rank = p + r0}

/-- 把有理仅需规定行实例堆叠为 `[L₀;C]` 实例。 -/
def ratOnlyToSlotStack {n p r0 : ℕ} (I : RatOnlySlotInstances n p r0) :
    RatSlotStackInstances n p r0 :=
  ⟨ratStackData I.val,
    by rw [toReal_ratStackData]; exact I.2.1,
    (congrArg ratStackData (ratUnstackData_stackData I.val)).symm,
    by rw [ratUnstackData_stackData]; exact I.2.2.1,
    by rw [ratUnstackData_stackData]; exact I.2.2.2⟩

/-- 从有理 `[L₀;C]` 像实例取回仅需规定行实例。 -/
def ratSlotStackToOnly {n p r0 : ℕ} (J : RatSlotStackInstances n p r0) :
    RatOnlySlotInstances n p r0 :=
  ⟨ratUnstackData J.val,
    by rw [toReal_ratUnstackData]; exact J.2.1,
    J.2.2.2.1, J.2.2.2.2⟩

@[simp] theorem ratOnlyToSlotStack_val {n p r0 : ℕ} (I : RatOnlySlotInstances n p r0) :
    (ratOnlyToSlotStack I).val = ratStackData I.val := rfl

@[simp] theorem ratSlotStackToOnly_val {n p r0 : ℕ} (J : RatSlotStackInstances n p r0) :
    (ratSlotStackToOnly J).val = ratUnstackData J.val := rfl

/-- 有理 io 接受性与堆叠后的 slot 接受性一致。 -/
theorem ratAccept_io_eq_slot_stack {n p r0 : ℕ} (D : RatSystemData n p r0)
    (hC : (D.toReal).C.rank = p) (hL0 : (D.toReal).L0.rank = r0)
    (hCL : (Matrix.fromRows (D.toReal).C (D.toReal).L0).rank = p + r0)
    (x : RatCandidate n) :
    ratAccept .io D x ↔ ratAccept .slot (ratStackData D) x := by
  unfold ratAccept
  rw [toReal_ratStackData]
  exact Set.ext_iff.mp (acceptSet_io_eq_slot_stack D.toReal hC hL0 hCL)
    ⟨x.1, x.2.map (fun q : ℚ => (q : ℝ))⟩

/-- 有理 `[L₀;C]` 像实例的 slot 接受性与删去 `C` 块后的 io 接受性一致。 -/
theorem ratAccept_slot_eq_io_unstack_stack {n p r0 : ℕ}
    (J : RatSlotStackInstances n p r0) (x : RatCandidate n) :
    ratAccept .slot J.val x ↔ ratAccept .io (ratUnstackData J.val) x := by
  have hE : J.val = ratStackData (ratUnstackData J.val) := J.2.2.1
  have hC : ((ratUnstackData J.val).toReal).C.rank = p := by
    rw [toReal_ratUnstackData]
    exact J.2.1
  conv_lhs => rw [hE]
  exact (ratAccept_io_eq_slot_stack (ratUnstackData J.val) hC J.2.2.2.1
    J.2.2.2.2 x).symm

/-- 有理仅需规定行模型到其 `[L₀;C]` 像实例的语义归约。 -/
def ratOnlySlotToStackReduction {n p r0 : ℕ} :
    ModelReduction
      (fun _ : RatOnlySlotInstances n p r0 => RatCandidate n)
      (fun _ : RatSlotStackInstances n p r0 => RatCandidate n)
      (fun I : RatOnlySlotInstances n p r0 => ratAcceptSet .io I.val)
      (fun J : RatSlotStackInstances n p r0 => ratAcceptSet .slot J.val) where
  toInst := ratOnlyToSlotStack
  toSol := fun _ x => x
  nonempty_iff := by
    intro I
    have hset : ratAcceptSet .slot (ratStackData I.val) = ratAcceptSet .io I.val := by
      ext x
      exact (ratAccept_io_eq_slot_stack I.val I.2.1 I.2.2.1 I.2.2.2 x).symm
    show (ratAcceptSet .slot (ratStackData I.val)).Nonempty ↔
      (ratAcceptSet .io I.val).Nonempty
    rw [hset]
  maps_acceptable := by
    intro I x hx
    change x ∈ ratAcceptSet .slot (ratStackData I.val) at hx
    exact (ratAccept_io_eq_slot_stack I.val I.2.1 I.2.2.1 I.2.2.2 x).mpr hx

/-- 有理 `[L₀;C]` 像实例到仅需规定行模型的语义归约。 -/
def ratSlotStackToOnlyReduction {n p r0 : ℕ} :
    ModelReduction
      (fun _ : RatSlotStackInstances n p r0 => RatCandidate n)
      (fun _ : RatOnlySlotInstances n p r0 => RatCandidate n)
      (fun J : RatSlotStackInstances n p r0 => ratAcceptSet .slot J.val)
      (fun I : RatOnlySlotInstances n p r0 => ratAcceptSet .io I.val) where
  toInst := ratSlotStackToOnly
  toSol := fun _ x => x
  nonempty_iff := by
    intro J
    have hset : ratAcceptSet .slot J.val =
        ratAcceptSet .io (ratUnstackData J.val) := by
      ext x
      exact ratAccept_slot_eq_io_unstack_stack J x
    show (ratAcceptSet .io (ratUnstackData J.val)).Nonempty ↔
      (ratAcceptSet .slot J.val).Nonempty
    rw [hset]
  maps_acceptable := by
    intro J x hx
    change x ∈ ratAcceptSet .io (ratUnstackData J.val) at hx
    exact (ratAccept_slot_eq_io_unstack_stack J x).mpr hx

/-- 有理层的 Claim 01.03.02.5 语义等价，实例映射为实际的 `stackData`/`unstackData`。 -/
theorem rat_onlySlotNeeded {n p r0 : ℕ} :
    ModelEquiv
      (fun _ : RatOnlySlotInstances n p r0 => RatCandidate n)
      (fun _ : RatSlotStackInstances n p r0 => RatCandidate n)
      (fun I : RatOnlySlotInstances n p r0 => ratAcceptSet .io I.val)
      (fun J : RatSlotStackInstances n p r0 => ratAcceptSet .slot J.val) :=
  ⟨⟨ratOnlySlotToStackReduction⟩, ⟨ratSlotStackToOnlyReduction⟩⟩

end Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.ModelRelationsAndReductions
