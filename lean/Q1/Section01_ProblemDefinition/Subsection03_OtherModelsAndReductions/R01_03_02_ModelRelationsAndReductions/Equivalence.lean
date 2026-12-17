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

/-- 行满秩模型到规定行模型的语义等价（在 `rank L₀ = r₀` 的实例类上）。 -/
abbrev FullInstances (n p r0 : ℕ) : Type :=
  {D : SystemData n p r0 // D.L0.rank = r0}

/-- 仅需规定行模型的实例类。 -/
abbrev OnlySlotInstances (n p r0 : ℕ) : Type :=
  {D : SystemData n p r0 //
    D.C.rank = p ∧ D.L0.rank = r0 ∧
      (Matrix.fromRows D.C D.L0).rank = p + r0}

/-- Claim 01.03.02.3：输出独立模型与扩充行满秩模型的等价。 -/
theorem io_equiv_full {n p r0 : ℕ} :
    ModelEquiv
      (fun I : IOInstances n p r0 => Candidate I.val)
      (fun I : IOInstances n p r0 => Candidate I.val)
      (fun I : IOInstances n p r0 => AcceptSet .io I.val)
      (fun I : IOInstances n p r0 => AcceptSet .full (stackData I.val)) := by
  classical
  have h1 : ∀ I : IOInstances n p r0,
      AcceptSet .full (stackData I.val) = AcceptSet .io I.val := by
    intro I
    exact (acceptSet_io_eq_full_stack I.val I.2).symm
  have h2 : ∀ I : IOInstances n p r0,
      AcceptSet .io I.val = AcceptSet .full (stackData I.val) := by
    intro I
    exact acceptSet_io_eq_full_stack I.val I.2
  exact ⟨⟨modelReduction_of_accept_eq h1⟩, ⟨modelReduction_of_accept_eq h2⟩⟩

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

/-- Claim 01.03.02.5：仅需考虑固定行块为 `[L₀;C]` 的规定行模型。 -/
theorem onlySlotNeeded {n p r0 : ℕ} :
    ModelEquiv
      (fun I : OnlySlotInstances n p r0 => Candidate (stackData I.val))
      (fun I : OnlySlotInstances n p r0 => Candidate (stackData I.val))
      (fun I : OnlySlotInstances n p r0 => AcceptSet .io I.val)
      (fun I : OnlySlotInstances n p r0 => AcceptSet .slot (stackData I.val)) := by
  classical
  have h1 : ∀ I : OnlySlotInstances n p r0,
      AcceptSet .slot (stackData I.val) = AcceptSet .io I.val := by
    intro I
    exact (acceptSet_io_eq_slot_stack I.val I.2.1 I.2.2.1 I.2.2.2).symm
  have h2 : ∀ I : OnlySlotInstances n p r0,
      AcceptSet .io I.val = AcceptSet .slot (stackData I.val) := by
    intro I
    exact acceptSet_io_eq_slot_stack I.val I.2.1 I.2.2.1 I.2.2.2
  exact ⟨⟨modelReduction_of_accept_eq h1⟩, ⟨modelReduction_of_accept_eq h2⟩⟩

end Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.ModelRelationsAndReductions
