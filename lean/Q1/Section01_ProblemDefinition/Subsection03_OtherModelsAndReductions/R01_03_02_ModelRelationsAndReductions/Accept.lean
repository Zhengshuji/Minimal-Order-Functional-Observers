import Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.R01_03_02_ModelRelationsAndReductions.Stack
import Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.R01_02_02_ProblemDecomposition.Main

/-!
`Q1/Section01_ProblemDefinition/Subsection03_OtherModelsAndReductions/R01_03_02_ModelRelationsAndReductions/Accept.lean`

模型的最小自由行数与最优可接受解集；输出独立/行满秩/规定行模型的零阶与最小取值比较。
-/

namespace Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.ModelRelationsAndReductions

open Matrix
open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion
open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel
open Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.OtherModels
open Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.ProblemDecomposition

/-- 实例 `D` 的候选自由行块空间。 -/
abbrev Candidate {n p r0 : ℕ} (D : SystemData n p r0) : Type :=
  Σ r : ℕ, Matrix (Fin r) (Fin n) ℝ

/-- 模型 `μ` 在实例 `D` 上的最小可行自由行数。 -/
noncomputable def FreeMin {n p r0 : ℕ} (μ : Mod) (D : SystemData n p r0) : WithTop ℕ :=
  minOfNatSet {r : ℕ | FeasibleModel μ D r}

/-- `R` 是模型 `μ` 的最小自由行数处的一个可接受设计。 -/
def Accept {n p r0 : ℕ} (μ : Mod) (D : SystemData n p r0) (r : ℕ)
    (R : Matrix (Fin r) (Fin n) ℝ) : Prop :=
  ModelValid μ D r R ∧ FreeMin μ D = (r : WithTop ℕ)

/-- 模型 `μ` 在实例 `D` 上的可接受解集。 -/
def AcceptSet {n p r0 : ℕ} (μ : Mod) (D : SystemData n p r0) : Set (Candidate D) :=
  {x | Accept μ D x.1 x.2}

theorem freeMin_io_eq_full_stack {n p r0 : ℕ} (D : SystemData n p r0)
    (hC : D.C.rank = p) :
    FreeMin .io D = FreeMin .full (stackData D) := by
  classical
  unfold FreeMin
  congr 1
  ext r
  constructor
  · rintro ⟨R, hR⟩
    exact ⟨R, (modelValid_io_iff_full_stack D hC r R).mp hR⟩
  · rintro ⟨R, hR⟩
    exact ⟨R, (modelValid_io_iff_full_stack D hC r R).mpr hR⟩

theorem accept_io_eq_full_stack {n p r0 : ℕ} (D : SystemData n p r0)
    (hC : D.C.rank = p) (r : ℕ) (R : Matrix (Fin r) (Fin n) ℝ) :
    Accept .io D r R ↔ Accept .full (stackData D) r R := by
  classical
  simp [Accept, modelValid_io_iff_full_stack D hC r R, freeMin_io_eq_full_stack D hC]

/-- 行满秩可行设计是规定行可行设计。 -/
theorem feasibleModel_full_le_slot {n p r0 : ℕ} (D : SystemData n p r0) {r : ℕ}
    (h : FeasibleModel .full D r) : FeasibleModel .slot D r := by
  obtain ⟨R, hR⟩ := h
  exact ⟨R, hR.1⟩

/-- 规定行可行设计可压缩为行满秩可行设计，且自由行数不增。 -/
theorem feasibleModel_full_of_slot_compressed {n p r0 : ℕ} (D : SystemData n p r0)
    (hrank0 : D.L0.rank = r0) {r : ℕ} (h : FeasibleModel .slot D r) :
    ∃ r' ≤ r, FeasibleModel .full D r' := by
  classical
  obtain ⟨R, hR⟩ := h
  have hge := rank_ge_of_validRows D hrank0 hR
  have hLle : (Matrix.fromRows D.L0 R).rank ≤ r0 + r := by
    have hcard : Fintype.card (Fin r0 ⊕ Fin r) = r0 + r := by simp
    have hle := Matrix.rank_le_card_height (Matrix.fromRows D.L0 R)
    simpa [hcard] using hle
  obtain ⟨R', hR', hrank'⟩ := exists_validRows_of_rank D hrank0 hR
  refine ⟨(Matrix.fromRows D.L0 R).rank - r0, ?_, ?_⟩
  · omega
  · refine ⟨R', hR', ?_⟩
    rw [hrank']
    omega

theorem freeMin_full_eq_slot {n p r0 : ℕ} (D : SystemData n p r0)
    (hrank0 : D.L0.rank = r0) :
    FreeMin .full D = FreeMin .slot D := by
  classical
  unfold FreeMin
  let Sslot : Set ℕ := {r : ℕ | FeasibleModel .slot D r}
  let Sfull : Set ℕ := {r : ℕ | FeasibleModel .full D r}
  by_cases hS : ∃ r, FeasibleModel .slot D r
  · obtain ⟨m, hmMem, hmEq⟩ := minOfNatSet_exists_mem Sslot hS
    obtain ⟨r', hr'le, hfullFeas⟩ := feasibleModel_full_of_slot_compressed D hrank0 hmMem
    have hFullNonempty : ∃ r, FeasibleModel .full D r := ⟨r', hfullFeas⟩
    apply le_antisymm
    · calc
        minOfNatSet Sfull ≤ (r' : WithTop ℕ) :=
          minOfNatSet_le hFullNonempty hfullFeas
        _ ≤ (m : WithTop ℕ) := by exact_mod_cast hr'le
        _ = minOfNatSet Sslot := hmEq.symm
    · obtain ⟨n', hnMem, hnEq⟩ := minOfNatSet_exists_mem Sfull hFullNonempty
      have hslotMem : FeasibleModel .slot D n' := feasibleModel_full_le_slot D hnMem
      calc
        minOfNatSet Sslot ≤ (n' : WithTop ℕ) := minOfNatSet_le hS hslotMem
        _ = minOfNatSet Sfull := hnEq.symm
  · have hNoFull : ¬ ∃ r, FeasibleModel .full D r := by
      rintro ⟨r, hf⟩
      exact hS ⟨r, feasibleModel_full_le_slot D hf⟩
    change minOfNatSet Sfull = minOfNatSet Sslot
    rw [(minOfNatSet_eq_top_iff Sfull).mpr hNoFull,
      (minOfNatSet_eq_top_iff Sslot).mpr hS]

/-- Claim 01.03.02.4 的逐设计部分：在规定行满秩前提下，最小处可行解完全一致。 -/
theorem accept_full_eq_slot {n p r0 : ℕ} (D : SystemData n p r0)
    (hrank0 : D.L0.rank = r0) (r : ℕ) (R : Matrix (Fin r) (Fin n) ℝ) :
    Accept .full D r R ↔ Accept .slot D r R := by
  classical
  have hmin := freeMin_full_eq_slot D hrank0
  constructor
  · rintro ⟨hval, hmin_eq⟩
    refine ⟨hval.1, ?_⟩
    rw [← hmin]
    exact hmin_eq
  · rintro ⟨hval, hmin_eq⟩
    have hminFull : FreeMin .full D = (r : WithTop ℕ) := by
      rw [hmin]
      exact hmin_eq
    have hge := rank_ge_of_validRows D hrank0 hval
    have hLle : (Matrix.fromRows D.L0 R).rank ≤ r0 + r := by
      have hcard : Fintype.card (Fin r0 ⊕ Fin r) = r0 + r := by simp
      have hle := Matrix.rank_le_card_height (Matrix.fromRows D.L0 R)
      simpa [hcard] using hle
    obtain ⟨R', hR', hrank'⟩ := exists_validRows_of_rank D hrank0 hval
    let r' := (Matrix.fromRows D.L0 R).rank - r0
    have hfullVal' : ModelValid .full D r' R' := by
      refine ⟨hR', ?_⟩
      rw [hrank']
      dsimp [r']
      omega
    have hFullFeas : FeasibleModel .full D r' := ⟨R', hfullVal'⟩
    have hminLe : FreeMin .full D ≤ (r' : WithTop ℕ) := by
      unfold FreeMin
      exact minOfNatSet_le ⟨r', hFullFeas⟩ hFullFeas
    have hrle : r ≤ r' := by
      have hle : (r : WithTop ℕ) ≤ (r' : WithTop ℕ) := by
        rw [← hminFull]
        exact hminLe
      exact_mod_cast hle
    have hr'le : r' ≤ r := by
      dsimp [r']
      omega
    have hrr : r' = r := le_antisymm hr'le hrle
    have hrankEq : (Matrix.fromRows D.L0 R).rank = r0 + r := by
      have : (Matrix.fromRows D.L0 R).rank - r0 = r := by
        simpa [r'] using hrr
      omega
    exact ⟨⟨hval, hrankEq⟩, hminFull⟩

theorem acceptSet_io_eq_full_stack {n p r0 : ℕ} (D : SystemData n p r0)
    (hC : D.C.rank = p) :
    AcceptSet .io D = AcceptSet .full (stackData D) := by
  classical
  ext x
  rcases x with ⟨r, R⟩
  exact accept_io_eq_full_stack D hC r R

theorem acceptSet_full_eq_slot {n p r0 : ℕ} (D : SystemData n p r0)
    (hrank0 : D.L0.rank = r0) :
    AcceptSet .full D = AcceptSet .slot D := by
  classical
  ext x
  rcases x with ⟨r, R⟩
  exact accept_full_eq_slot D hrank0 r R

theorem stackData_L0_rank_eq {n p r0 : ℕ} (D : SystemData n p r0)
    (h : (Matrix.fromRows D.C D.L0).rank = p + r0) :
    (stackData D).L0.rank = r0 + p := by
  classical
  dsimp [stackData]
  have hrow : rowSpace (rowStack D.L0 D.C) = rowSpace (Matrix.fromRows D.C D.L0) := by
    rw [rowSpace_rowStack, rowSpace_fromRows]
    ac_rfl
  rw [rank_eq_finrank_rowSpace, hrow, ← rank_eq_finrank_rowSpace, h]
  omega

theorem acceptSet_io_eq_slot_stack {n p r0 : ℕ} (D : SystemData n p r0)
    (hC : D.C.rank = p) (_hL0 : D.L0.rank = r0)
    (hCL : (Matrix.fromRows D.C D.L0).rank = p + r0) :
    AcceptSet .io D = AcceptSet .slot (stackData D) := by
  have h1 := acceptSet_io_eq_full_stack D hC
  have h2 := acceptSet_full_eq_slot (stackData D) (stackData_L0_rank_eq D hCL)
  rw [h1, h2]

end Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.ModelRelationsAndReductions
