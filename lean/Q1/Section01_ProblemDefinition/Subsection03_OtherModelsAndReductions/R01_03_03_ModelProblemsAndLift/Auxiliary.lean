import Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.R01_03_03_ModelProblemsAndLift.Definitions

/-!
`Q1/Section01_ProblemDefinition/Subsection03_OtherModelsAndReductions/R01_03_03_ModelProblemsAndLift/Auxiliary.lean`

01.03.03 的辅助事实：模型最小行数与最小阶的刻画。
-/

namespace Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.ModelProblemsAndLift

open Matrix
open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel
open Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.ProblemDecomposition
open Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.OtherModels
open Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.ModelRelationsAndReductions

theorem modelFeasible_slot_iff_feasible {n p r0 : ℕ} (D : SystemData n p r0) (q : ℕ) :
    ModelFeasible .slot D q ↔ Feasible D q := Iff.rfl

theorem MINDEC_mu_slot_eq_qMin {n p r0 : ℕ} (D : SystemData n p r0) :
    MINDEC_mu .slot D = qMin D := by
  rfl

theorem MINDEC_mu_eq_r0_add_FreeMin {n p r0 : ℕ} (μ : Mod) (D : SystemData n p r0) :
    MINDEC_mu μ D = (r0 : WithTop ℕ) + FreeMin μ D := by
  classical
  let S : Set ℕ := {r | FeasibleModel μ D r}
  let T : Set ℕ := {q | ModelFeasible μ D q}
  change minOfNatSet T = (r0 : WithTop ℕ) + minOfNatSet S
  by_cases hS : ∃ r, r ∈ S
  · obtain ⟨m, hm, hmEq⟩ := minOfNatSet_exists_mem S hS
    have hT : ∃ q, q ∈ T := by
      refine ⟨r0 + m, ?_, ?_⟩
      · exact Nat.le_add_right r0 m
      · simpa [T, S] using hm
    apply le_antisymm
    · have hmemT : r0 + m ∈ T := by
        refine ⟨Nat.le_add_right r0 m, ?_⟩
        simpa [T, S] using hm
      calc
        minOfNatSet T ≤ ((r0 + m : ℕ) : WithTop ℕ) :=
          minOfNatSet_le hT hmemT
        _ = (r0 : WithTop ℕ) + (m : WithTop ℕ) := by rw [Nat.cast_add]
        _ = (r0 : WithTop ℕ) + minOfNatSet S := by rw [hmEq]
    · obtain ⟨q, hqT, hqEq⟩ := minOfNatSet_exists_mem T hT
      have hqFree : q - r0 ∈ S := hqT.2
      have hMinS : minOfNatSet S ≤ ((q - r0 : ℕ) : WithTop ℕ) :=
        minOfNatSet_le hS hqFree
      have hqge : r0 ≤ q := hqT.1
      calc
        (r0 : WithTop ℕ) + minOfNatSet S
            ≤ (r0 : WithTop ℕ) + ((q - r0 : ℕ) : WithTop ℕ) :=
              add_le_add le_rfl hMinS
        _ = ((r0 + (q - r0) : ℕ) : WithTop ℕ) := by rw [Nat.cast_add]
        _ = (q : WithTop ℕ) := by rw [Nat.add_sub_of_le hqge]
        _ = minOfNatSet T := hqEq.symm
  · have hTempty : ¬ ∃ q, q ∈ T := by
      rintro ⟨q, hqT⟩
      exact hS ⟨q - r0, hqT.2⟩
    have hStop := (minOfNatSet_eq_top_iff S).mpr hS
    have hTtop := (minOfNatSet_eq_top_iff T).mpr hTempty
    rw [hStop, hTtop]
    simp

theorem modelFeasible_of_MINDEC_mu_eq {n p r0 : ℕ} (μ : Mod) (D : SystemData n p r0)
    {q : ℕ} (h : MINDEC_mu μ D = (q : WithTop ℕ)) :
    ModelFeasible μ D q := by
  classical
  let T : Set ℕ := {q : ℕ | ModelFeasible μ D q}
  change minOfNatSet T = (q : WithTop ℕ) at h
  have hne : ∃ n, n ∈ T := by
    by_contra hno
    have htop := (minOfNatSet_eq_top_iff T).mpr hno
    rw [htop] at h
    exact WithTop.coe_ne_top h.symm
  obtain ⟨m, hm, hmEq⟩ := minOfNatSet_exists_mem T hne
  have hmq : m = q := by
    have : (m : WithTop ℕ) = (q : WithTop ℕ) := by
      rw [← hmEq]
      exact h
    exact_mod_cast this
  subst m
  exact hm

theorem MINDEC_mu_full_eq_qMin {n p r0 : ℕ} (D : SystemData n p r0)
    (hrank0 : D.L0.rank = r0) :
    MINDEC_mu .full D = qMin D := by
  calc
    MINDEC_mu .full D = (r0 : WithTop ℕ) + FreeMin .full D :=
      MINDEC_mu_eq_r0_add_FreeMin .full D
    _ = (r0 : WithTop ℕ) + FreeMin .slot D := by
      rw [freeMin_full_eq_slot D hrank0]
    _ = MINDEC_mu .slot D := (MINDEC_mu_eq_r0_add_FreeMin .slot D).symm
    _ = qMin D := MINDEC_mu_slot_eq_qMin D

theorem full_valid_order {n p r0 : ℕ} (D : SystemData n p r0) {r : ℕ}
    {R : Matrix (Fin r) (Fin n) ℝ} (h : ModelValid .full D r R) :
    ord (Matrix.fromRows D.L0 R) = r0 + r := by
  rcases h with ⟨_, hrank⟩
  rw [ord]
  exact hrank

theorem io_valid_order {n p r0 : ℕ} (D : SystemData n p r0) {r : ℕ}
    {R : Matrix (Fin r) (Fin n) ℝ} (h : ModelValid .io D r R) :
    ord (Matrix.fromRows D.L0 R) = r0 + r := by
  classical
  rcases h with ⟨_, hio⟩
  let L : Matrix (Fin r0 ⊕ Fin r) (Fin n) ℝ := Matrix.fromRows D.L0 R
  have hLle : L.rank ≤ r0 + r := by
    have hcard : Fintype.card (Fin r0 ⊕ Fin r) = r0 + r := by simp
    have hle := Matrix.rank_le_card_height L
    simpa [hcard] using hle
  have hCLle : (Matrix.fromRows D.C L).rank ≤ D.C.rank + L.rank :=
    rank_fromRows_le D.C L
  have hge : r0 + r ≤ L.rank := by
    have := hio
    change (Matrix.fromRows D.C L).rank = D.C.rank + (r0 + r) at this
    omega
  have hLrank : L.rank = r0 + r := le_antisymm hLle hge
  rw [ord]
  exact hLrank

theorem modelOrders_slot_eq_orderSpectrum {n p r0 : ℕ} (D : SystemData n p r0) :
    modelOrders .slot D = orderSpectrum D := by
  rfl

theorem modelOrders_full_eq_feasibleQ {n p r0 : ℕ} (D : SystemData n p r0) :
    modelOrders .full D = {q | ModelFeasible .full D q} := by
  classical
  ext q
  constructor
  · rintro ⟨r, R, hval, hord⟩
    have hq : q = r0 + r := by
      rw [← hord]
      exact full_valid_order D hval
    refine ⟨?_, ?_⟩
    · omega
    · rw [show q - r0 = r by omega]
      exact ⟨R, hval⟩
  · rintro ⟨hqge, R, hR⟩
    refine ⟨q - r0, R, hR, ?_⟩
    rw [full_valid_order D hR, Nat.add_sub_of_le hqge]

theorem modelOrders_io_eq_feasibleQ {n p r0 : ℕ} (D : SystemData n p r0) :
    modelOrders .io D = {q | ModelFeasible .io D q} := by
  classical
  ext q
  constructor
  · rintro ⟨r, R, hval, hord⟩
    have hq : q = r0 + r := by
      rw [← hord]
      exact io_valid_order D hval
    refine ⟨?_, ?_⟩
    · omega
    · rw [show q - r0 = r by omega]
      exact ⟨R, hval⟩
  · rintro ⟨hqge, R, hR⟩
    refine ⟨q - r0, R, hR, ?_⟩
    rw [io_valid_order D hR, Nat.add_sub_of_le hqge]

theorem OPT_mu_eq_MINDEC_mu_slot {n p r0 : ℕ} (D : SystemData n p r0)
    (hrank0 : D.L0.rank = r0) :
    OPT_mu .slot D = MINDEC_mu .slot D := by
  have hOPT : OPT D = MINDEC D := OPT_eq_MINDEC D hrank0
  calc
    OPT_mu .slot D = OPT D := by
      change minOfNatSet (modelOrders .slot D) = OPT D
      rw [modelOrders_slot_eq_orderSpectrum]
      rfl
    _ = MINDEC D := hOPT
    _ = qMin D := rfl
    _ = MINDEC_mu .slot D := (MINDEC_mu_slot_eq_qMin D).symm

theorem not_modelFeasible_of_MINDEC_mu_eq_top {n p r0 : ℕ} (μ : Mod)
    (D : SystemData n p r0) (h : MINDEC_mu μ D = ⊤) :
    ¬ ∃ q, ModelFeasible μ D q := by
  classical
  unfold MINDEC_mu at h
  simpa using (minOfNatSet_eq_top_iff {q : ℕ | ModelFeasible μ D q}).mp h

theorem OPT_mu_slot_eq_OPT {n p r0 : ℕ} (D : SystemData n p r0)
    (hrank0 : D.L0.rank = r0) :
    OPT_mu .slot D = OPT D := by
  calc
    OPT_mu .slot D = MINDEC_mu .slot D := OPT_mu_eq_MINDEC_mu_slot D hrank0
    _ = qMin D := MINDEC_mu_slot_eq_qMin D
    _ = OPT D := (OPT_eq_MINDEC D hrank0).symm

theorem OPT_mu_eq_MINDEC_mu_full {n p r0 : ℕ} (D : SystemData n p r0) :
    OPT_mu .full D = MINDEC_mu .full D := by
  unfold OPT_mu MINDEC_mu
  rw [modelOrders_full_eq_feasibleQ]

theorem OPT_mu_eq_MINDEC_mu_io {n p r0 : ℕ} (D : SystemData n p r0) :
    OPT_mu .io D = MINDEC_mu .io D := by
  unfold OPT_mu MINDEC_mu
  rw [modelOrders_io_eq_feasibleQ]

end Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.ModelProblemsAndLift
