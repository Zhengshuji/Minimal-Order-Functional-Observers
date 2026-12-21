import Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.R01_03_02_ModelRelationsAndReductions.Accept
import Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.R01_03_02_ModelRelationsAndReductions.Definitions

/-!
`Q1/Section01_ProblemDefinition/Subsection03_OtherModelsAndReductions/R01_03_02_ModelRelationsAndReductions/Equivalence.lean`

01.03.02 的模型等价主定理。
-/

namespace Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.ModelRelationsAndReductions

open Matrix
open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel
open Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.OtherModels

/-- Claim 01.03.02.1：模型包含关系。 -/
theorem feasibleSet_inclusion {n p r0 : ℕ} (D : SystemData n p r0) (q : ℕ) :
    ModelFIND .io D q ⊆ ModelFIND .full D q ∧
      ModelFIND .full D q ⊆ ModelFIND .slot D q := by
  classical
  constructor
  · intro R hR
    rcases hR with ⟨hq, hio⟩
    rcases hio with ⟨hval, hrank⟩
    refine ⟨hq, hval, ?_⟩
    have hL : (Matrix.fromRows D.L0 R).rank ≤ r0 + (q - r0) := by
      have hcard : Fintype.card (Fin r0 ⊕ Fin (q - r0)) = q := by
        simp
        exact Nat.add_sub_of_le hq
      have hle := Matrix.rank_le_card_height (Matrix.fromRows D.L0 R)
      have hle' : (Matrix.fromRows D.L0 R).rank ≤ q := by
        simpa [hcard] using hle
      omega
    have hC : (Matrix.fromRows D.C (Matrix.fromRows D.L0 R)).rank ≤
        D.C.rank + (Matrix.fromRows D.L0 R).rank :=
      rank_fromRows_le D.C (Matrix.fromRows D.L0 R)
    have hge : r0 + (q - r0) ≤ (Matrix.fromRows D.L0 R).rank := by
      have := hrank
      omega
    have hLq : (Matrix.fromRows D.L0 R).rank = q := by
      have hq' : r0 + (q - r0) = q := Nat.add_sub_of_le hq
      omega
    -- `ModelValid .full`: rank of the total block equals `r0 + (q-r0)`.
    have hfullRank : (Matrix.fromRows D.L0 R).rank = r0 + (q - r0) := by
      rw [hLq]
      omega
    simpa [ModelValid] using hfullRank
  · intro R hR
    rcases hR with ⟨hq, hval, _⟩
    exact ⟨hq, hval⟩

/-- 输出独立模型到扩张行满秩模型的语义等价。 -/
abbrev IOInstances (n p r0 : ℕ) : Type :=
  {D : SystemData n p r0 // D.C.rank = p}

/-- 固定行块为某个 `[L₀;C]` 的扩张行满秩模型实例（即输出独立实例在行堆叠下的像）。 -/
abbrev FullStackInstances (n p r0 : ℕ) : Type :=
  {D : SystemData n p (r0 + p) //
    D.C.rank = p ∧ D = stackData (unstackData D)}

/-- 输出独立实例到其固定行块 `[L₀;C]` 的实例的映射。 -/
def ioToFullStack {n p r0 : ℕ} (I : IOInstances n p r0) :
    FullStackInstances n p r0 :=
  ⟨stackData I.val, I.2, by
    have h := unstackData_stackData I.val
    show stackData I.val = stackData (unstackData (stackData I.val))
    rw [h]⟩

/-- 固定行块 `[L₀;C]` 的实例删去 `C` 块，回到输出独立实例。 -/
def fullStackToIO {n p r0 : ℕ} (J : FullStackInstances n p r0) :
    IOInstances n p r0 :=
  ⟨unstackData J.val, J.2.1⟩

@[simp] theorem ioToFullStack_val {n p r0 : ℕ} (I : IOInstances n p r0) :
    (ioToFullStack I).val = stackData I.val := rfl

@[simp] theorem fullStackToIO_val {n p r0 : ℕ} (J : FullStackInstances n p r0) :
    (fullStackToIO J).val = unstackData J.val := rfl

/-- 行满秩模型到规定行模型的语义等价（在 `rank L₀ = r₀` 的实例类上）。 -/
abbrev FullInstances (n p r0 : ℕ) : Type :=
  {D : SystemData n p r0 // D.L0.rank = r0}

/-- 仅需规定行模型的实例类。 -/
abbrev OnlySlotInstances (n p r0 : ℕ) : Type :=
  {D : SystemData n p r0 //
    D.C.rank = p ∧ D.L0.rank = r0 ∧
      (Matrix.fromRows D.C D.L0).rank = p + r0}

/-- 仅需规定行模型的 `[L₀;C]` 像实例类。 -/
abbrev SlotStackInstances (n p r0 : ℕ) : Type :=
  {D : SystemData n p (r0 + p) //
    D.C.rank = p ∧ D = stackData (unstackData D) ∧
      (unstackData D).L0.rank = r0 ∧
      (Matrix.fromRows (unstackData D).C (unstackData D).L0).rank = p + r0}

/-- 把仅需规定行实例堆叠为 `[L₀;C]` 实例。 -/
def onlyToSlotStack {n p r0 : ℕ} (I : OnlySlotInstances n p r0) :
    SlotStackInstances n p r0 :=
  ⟨stackData I.val, I.2.1, (congrArg stackData (unstackData_stackData I.val)).symm,
    by rw [unstackData_stackData]; exact I.2.2.1,
    by rw [unstackData_stackData]; exact I.2.2.2⟩

/-- 从 `[L₀;C]` 像实例取回仅需规定行实例。 -/
def slotStackToOnly {n p r0 : ℕ} (J : SlotStackInstances n p r0) :
    OnlySlotInstances n p r0 :=
  ⟨unstackData J.val, by change J.val.C.rank = p; exact J.2.1, J.2.2.2.1, J.2.2.2.2⟩

@[simp] theorem onlyToSlotStack_val {n p r0 : ℕ} (I : OnlySlotInstances n p r0) :
    (onlyToSlotStack I).val = stackData I.val := rfl

@[simp] theorem slotStackToOnly_val {n p r0 : ℕ} (J : SlotStackInstances n p r0) :
    (slotStackToOnly J).val = unstackData J.val := rfl

/-- Claim 01.03.02.3：输出独立模型与扩充行满秩模型的等价。 -/
theorem io_equiv_full {n p r0 : ℕ} :
    ModelEquiv
      (fun I : IOInstances n p r0 => Candidate I.val)
      (fun J : FullStackInstances n p r0 => Candidate J.val)
      (fun I : IOInstances n p r0 => AcceptSet .io I.val)
      (fun J : FullStackInstances n p r0 => AcceptSet .full J.val) := by
  classical
  refine ⟨⟨?_⟩, ⟨?_⟩⟩
  · refine
      { toInst := ioToFullStack
        toSol := fun _ x => x
        nonempty_iff := ?_
        maps_acceptable := ?_ }
    · intro I
      have h := acceptSet_io_eq_full_stack I.val I.2
      show (AcceptSet .full (stackData I.val)).Nonempty ↔ (AcceptSet .io I.val).Nonempty
      rw [← h]
    · intro I x hx
      have h := acceptSet_io_eq_full_stack I.val I.2
      change x ∈ AcceptSet .full (stackData I.val) at hx
      rw [← h] at hx
      exact hx
  · refine
      { toInst := fullStackToIO
        toSol := fun _ x => x
        nonempty_iff := ?_
        maps_acceptable := ?_ }
    · intro J
      have h := acceptSet_io_eq_full_stack (unstackData J.val) J.2.1
      have hJ : AcceptSet .full J.val =
          AcceptSet .full (stackData (unstackData J.val)) := by
        conv_lhs => rw [J.2.2]
      show (AcceptSet .io (unstackData J.val)).Nonempty ↔ (AcceptSet .full J.val).Nonempty
      rw [hJ, h]
    · intro J x hx
      have h := acceptSet_io_eq_full_stack (unstackData J.val) J.2.1
      have hJ : AcceptSet .full J.val =
          AcceptSet .full (stackData (unstackData J.val)) := by
        conv_lhs => rw [J.2.2]
      change x ∈ AcceptSet .io (unstackData J.val) at hx
      rw [h] at hx
      rw [hJ]
      exact hx

/-- Claim 01.03.02.4：行满秩模型与规定行模型的等价。 -/
theorem full_equiv_slot {n p r0 : ℕ} :
    ModelEquiv
      (fun I : FullInstances n p r0 => Candidate I.val)
      (fun I : FullInstances n p r0 => Candidate I.val)
      (fun I : FullInstances n p r0 => AcceptSet .full I.val)
      (fun I : FullInstances n p r0 => AcceptSet .slot I.val) := by
  classical
  have h1 : ∀ I : FullInstances n p r0,
      AcceptSet .slot I.val = AcceptSet .full I.val := by
    intro I
    exact (acceptSet_full_eq_slot I.val I.2).symm
  have h2 : ∀ I : FullInstances n p r0,
      AcceptSet .full I.val = AcceptSet .slot I.val := by
    intro I
    exact acceptSet_full_eq_slot I.val I.2
  exact ⟨⟨modelReduction_of_accept_eq h1⟩, ⟨modelReduction_of_accept_eq h2⟩⟩

/-- 仅需规定行模型到其 `[L₀;C]` 像实例的语义归约。 -/
def onlyToSlotStackReduction {n p r0 : ℕ} :
    ModelReduction
      (fun I : OnlySlotInstances n p r0 => Candidate I.val)
      (fun J : SlotStackInstances n p r0 => Candidate J.val)
      (fun I : OnlySlotInstances n p r0 => AcceptSet .io I.val)
      (fun J : SlotStackInstances n p r0 => AcceptSet .slot J.val) where
  toInst := onlyToSlotStack
  toSol := fun _ x => x
  nonempty_iff := by
    intro I
    have h := acceptSet_io_eq_slot_stack I.val I.2.1 I.2.2.1 I.2.2.2
    show (AcceptSet .slot (stackData I.val)).Nonempty ↔ (AcceptSet .io I.val).Nonempty
    rw [← h]
  maps_acceptable := by
    intro I x hx
    change x ∈ AcceptSet .slot (stackData I.val) at hx
    have h := acceptSet_io_eq_slot_stack I.val I.2.1 I.2.2.1 I.2.2.2
    rw [← h] at hx
    exact hx

/-- `[L₀;C]` 像实例到仅需规定行模型的语义归约。 -/
def slotStackToOnlyReduction {n p r0 : ℕ} :
    ModelReduction
      (fun J : SlotStackInstances n p r0 => Candidate J.val)
      (fun I : OnlySlotInstances n p r0 => Candidate I.val)
      (fun J : SlotStackInstances n p r0 => AcceptSet .slot J.val)
      (fun I : OnlySlotInstances n p r0 => AcceptSet .io I.val) where
  toInst := slotStackToOnly
  toSol := fun _ x => x
  nonempty_iff := by
    intro J
    have h := acceptSet_io_eq_slot_stack (unstackData J.val)
      (by change J.val.C.rank = p; exact J.2.1) J.2.2.2.1 J.2.2.2.2
    have hEq : AcceptSet .io (unstackData J.val) = AcceptSet .slot J.val := by
      rw [h]
      conv_rhs => rw [J.2.2.1]
    show (AcceptSet .io (unstackData J.val)).Nonempty ↔
      (AcceptSet .slot J.val).Nonempty
    rw [hEq]
  maps_acceptable := by
    intro J x hx
    have h := acceptSet_io_eq_slot_stack (unstackData J.val)
      (by change J.val.C.rank = p; exact J.2.1) J.2.2.2.1 J.2.2.2.2
    have hEq : AcceptSet .io (unstackData J.val) = AcceptSet .slot J.val := by
      rw [h]
      conv_rhs => rw [J.2.2.1]
    change x ∈ AcceptSet .io (unstackData J.val) at hx
    rw [hEq] at hx
    exact hx

/-- Claim 01.03.02.5：仅需考虑固定行块为 `[L₀;C]` 的规定行模型。 -/
theorem onlySlotNeeded {n p r0 : ℕ} :
    ModelEquiv
      (fun I : OnlySlotInstances n p r0 => Candidate I.val)
      (fun J : SlotStackInstances n p r0 => Candidate J.val)
      (fun I : OnlySlotInstances n p r0 => AcceptSet .io I.val)
      (fun J : SlotStackInstances n p r0 => AcceptSet .slot J.val) :=
  ⟨⟨onlyToSlotStackReduction⟩, ⟨slotStackToOnlyReduction⟩⟩

end Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.ModelRelationsAndReductions
