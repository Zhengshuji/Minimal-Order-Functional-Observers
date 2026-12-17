import Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.R01_02_02_ProblemDecomposition.Definitions
import Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.R00_02_02_Sandwich.Main

/-!
`Q1/Section01_ProblemDefinition/Subsection02_RowSlotProblems/R01_02_02_ProblemDecomposition/Equivalence.lean`

01.02.02 的两个 Claims：`OPT = MINDEC`（`rank L₀ = r₀` 时）与 `OPT + FIND` 框架。
通过把任意可行设计的行空间压缩成一组基，得到最小可行行数等于最小可行阶。
-/

namespace Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.ProblemDecomposition

open Matrix
open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel
open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion
open Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.Sandwich

/-- 规定行满秩时，任意可行设计的总行数不小于 `r₀`。 -/
theorem rank_ge_of_validRows {n p r0 : ℕ} (D : SystemData n p r0)
    (hrank0 : D.L0.rank = r0) {r : ℕ} {R : Matrix (Fin r) (Fin n) ℝ}
    (hR : ValidRows D r R) :
    r0 ≤ (Matrix.fromRows D.L0 R).rank := by
  classical
  have hmono : Module.finrank ℝ ↥(rowSpace D.L0) ≤
      Module.finrank ℝ ↥(rowSpace (Matrix.fromRows D.L0 R)) := by
    apply Submodule.finrank_mono
    rw [rowSpace_fromRows]
    exact le_sup_left
  have h1 : Module.finrank ℝ ↥(rowSpace D.L0) = D.L0.rank :=
    (rank_eq_finrank_rowSpace D.L0).symm
  have h2 : Module.finrank ℝ ↥(rowSpace (Matrix.fromRows D.L0 R)) =
      (Matrix.fromRows D.L0 R).rank :=
    (rank_eq_finrank_rowSpace (Matrix.fromRows D.L0 R)).symm
  rw [h1, h2] at hmono
  simpa [hrank0] using hmono

/-- 压缩引理：在 `rank L₀ = r₀` 下，任一可行设计可压缩为行数等于其秩的可行设计。 -/
theorem exists_validRows_of_rank {n p r0 : ℕ} (D : SystemData n p r0)
    (hrank0 : D.L0.rank = r0) {r : ℕ} {R : Matrix (Fin r) (Fin n) ℝ}
    (hR : ValidRows D r R) :
    ∃ R' : Matrix (Fin ((Matrix.fromRows D.L0 R).rank - r0)) (Fin n) ℝ,
      ValidRows D ((Matrix.fromRows D.L0 R).rank - r0) R' ∧
        (Matrix.fromRows D.L0 R').rank = (Matrix.fromRows D.L0 R).rank := by
  classical
  let L := Matrix.fromRows D.L0 R
  let W := rowSpace L
  let r' := L.rank - r0
  have hW0 : rowSpace (D.L0 * (1 : Matrix (Fin n) (Fin n) ℝ)) ≤ W := by
    rw [Matrix.mul_one]
    dsimp [W, L]
    rw [rowSpace_fromRows]
    exact le_sup_left
  have hWT : W ≤ rowSpace (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [rowSpace_one_eq_top]
    exact le_top
  have hWdim : Module.finrank ℝ ↥W = L.rank := by
    dsimp [W]
    rw [rank_eq_finrank_rowSpace]
  have hL0dim : Module.finrank ℝ ↥(rowSpace (D.L0 * (1 : Matrix (Fin n) (Fin n) ℝ))) = r0 := by
    rw [Matrix.mul_one, ← rank_eq_finrank_rowSpace, hrank0]
  have hge : r0 ≤ L.rank := by
    simpa [L] using rank_ge_of_validRows D hrank0 hR
  have hdim : Module.finrank ℝ ↥W ≤
      Module.finrank ℝ ↥(rowSpace (D.L0 * (1 : Matrix (Fin n) (Fin n) ℝ))) + r' := by
    rw [hWdim, hL0dim]
    dsimp [r']
    omega
  obtain ⟨R', hR'⟩ := (sandwich_criterion D.L0 (1 : Matrix (Fin n) (Fin n) ℝ)).2 W hW0 hWT hdim
  have hrowW : rowSpace (Matrix.fromRows D.L0 R') = W := by
    simpa [Matrix.mul_one] using hR'
  have hrow : rowSpace (Matrix.fromRows D.L0 R') = rowSpace L := by
    simpa [W] using hrowW
  have hcondL : rankConditionA D.C D.A L ∧ rankConditionB D.C D.A L := by
    simpa [ValidRows, L] using hR
  have hcondL' : rankConditionA D.C D.A (Matrix.fromRows D.L0 R') ∧
      rankConditionB D.C D.A (Matrix.fromRows D.L0 R') :=
    (rankConditions_congr_of_rowSpace_eq D.C D.A hrow.symm).mp hcondL
  have hvalid : ValidRows D (L.rank - r0) R' := by
    simpa [ValidRows] using hcondL'
  have hrank' : (Matrix.fromRows D.L0 R').rank = L.rank := by
    rw [rank_eq_finrank_rowSpace, rank_eq_finrank_rowSpace, hrow]
  exact ⟨R', hvalid, by simpa [L] using hrank'⟩

/-- Claim 01.02.02.7：`rank L₀ = r₀` 时，最小可行行数等于最小可行观测器阶。 -/
theorem OPT_eq_MINDEC {n p r0 : ℕ} (D : SystemData n p r0)
    (hrank0 : D.L0.rank = r0) :
    OPT D = MINDEC D := by
  classical
  apply le_antisymm
  · by_cases hT : ∃ q, Feasible D q
    · let q0 := firstFeasible D hT
      have hFEAS : Feasible D q0 := feasible_firstFeasible D hT
      have hQM : MINDEC D = (q0 : WithTop ℕ) := by
        simpa [MINDEC] using qMin_eq_find D hT
      obtain ⟨hq0, hfree⟩ := hFEAS
      obtain ⟨R, hR⟩ := hfree
      have hmem : ord (Matrix.fromRows D.L0 R) ∈ orderSpectrum D :=
        ⟨q0 - r0, R, hR, rfl⟩
      have hOPTle : OPT D ≤ (ord (Matrix.fromRows D.L0 R) : WithTop ℕ) := by
        unfold OPT
        exact minOfNatSet_le ⟨_, hmem⟩ hmem
      have hordle : ord (Matrix.fromRows D.L0 R) ≤ q0 := by
        rw [ord]
        have hcard : Fintype.card (Fin r0 ⊕ Fin (q0 - r0)) = q0 := by
          simp
          omega
        have hle := Matrix.rank_le_card_height (Matrix.fromRows D.L0 R)
        simpa [hcard] using hle
      calc
        OPT D ≤ (ord (Matrix.fromRows D.L0 R) : WithTop ℕ) := hOPTle
        _ ≤ (q0 : WithTop ℕ) := by exact_mod_cast hordle
        _ = MINDEC D := hQM.symm
    · have hQM : MINDEC D = ⊤ := by
        rw [MINDEC, qMin_eq_top_iff]
        exact hT
      rw [hQM]
      exact le_top
  · by_cases hS : ∃ o, o ∈ orderSpectrum D
    · obtain ⟨o, ho, hOPT⟩ := minOfNatSet_exists_mem (orderSpectrum D) hS
      obtain ⟨r, R, hR, hord⟩ := ho
      obtain ⟨R', hR', hrank'⟩ := exists_validRows_of_rank D hrank0 hR
      have hrank_ge := rank_ge_of_validRows D hrank0 hR
      have hord' : (Matrix.fromRows D.L0 R).rank = o := by
        simpa [ord] using hord
      have hFeas : Feasible D o := by
        refine ⟨by omega, ?_⟩
        rw [show o - r0 = (Matrix.fromRows D.L0 R).rank - r0 by omega]
        exact ⟨R', hR'⟩
      have hqmin : MINDEC D ≤ (o : WithTop ℕ) := by
        simpa [MINDEC] using qMin_le_of_feasible D hFeas
      change MINDEC D ≤ minOfNatSet (orderSpectrum D)
      rw [hOPT]
      exact hqmin
    · have hOPT : OPT D = ⊤ := by
        unfold OPT
        rw [minOfNatSet_eq_top_iff]
        exact hS
      rw [hOPT]
      exact le_top

/-- Claim 01.02.02.8（有限情形）：最小可行阶处任意可行自由行块都达到该阶并给出 `MINFIND` 解。 -/
theorem OPT_FIND_correct {n p r0 : ℕ} (D : SystemData n p r0)
    (hrank0 : D.L0.rank = r0) (q : ℕ) (hopt : OPT D = (q : WithTop ℕ)) :
    (∀ R : Matrix (Fin (q - r0)) (Fin n) ℝ,
      ValidRowBlock D q R → FIND_min D q R) ∧ MINFIND D := by
  classical
  have hMINDEC : MINDEC D = (q : WithTop ℕ) := by
    rw [← OPT_eq_MINDEC D hrank0, hopt]
  have hFeas : Feasible D q := by
    have hqFinite : MINDEC D ≠ ⊤ := by rw [hMINDEC]; simp
    have hExist : ∃ q', Feasible D q' := by
      by_contra hno
      apply hqFinite
      exact (qMin_eq_top_iff D).mpr hno
    have hq : q = firstFeasible D hExist := by
      have h := qMin_eq_find D hExist
      have hqMin : qMin D = (q : WithTop ℕ) := by
        simpa [MINDEC] using hMINDEC
      have h' : (q : WithTop ℕ) = (firstFeasible D hExist : WithTop ℕ) := by
        rw [← hqMin, h]
      exact_mod_cast h'
    rw [hq]
    exact feasible_firstFeasible D hExist
  have hAll : ∀ R : Matrix (Fin (q - r0)) (Fin n) ℝ,
      ValidRowBlock D q R → FIND_min D q R := by
    intro R hR
    have hordle : ord (Matrix.fromRows D.L0 R) ≤ q := by
      rw [ord]
      have hcard : Fintype.card (Fin r0 ⊕ Fin (q - r0)) = q := by
        simp
        exact Nat.add_sub_of_le hFeas.1
      have hle := Matrix.rank_le_card_height (Matrix.fromRows D.L0 R)
      simpa [hcard] using hle
    have hordge : (q : WithTop ℕ) ≤ (ord (Matrix.fromRows D.L0 R) : WithTop ℕ) := by
      have hmem : ord (Matrix.fromRows D.L0 R) ∈ orderSpectrum D :=
        ⟨q - r0, R, hR.2, rfl⟩
      have hmin : OPT D ≤ (ord (Matrix.fromRows D.L0 R) : WithTop ℕ) := by
        unfold OPT
        exact minOfNatSet_le ⟨_, hmem⟩ hmem
      rw [hopt] at hmin
      exact hmin
    have hordeq : ord (Matrix.fromRows D.L0 R) = q := by
      have hge' : q ≤ ord (Matrix.fromRows D.L0 R) := by
        exact_mod_cast hordge
      exact le_antisymm hordle hge'
    have hordOPT : ord (Matrix.fromRows D.L0 R) = OPT D := by
      rw [hopt]
      exact_mod_cast hordeq
    exact ⟨hR, hordOPT⟩
  constructor
  · exact hAll
  · obtain ⟨R, hRfree⟩ := hFeas.2
    have hRblock : ValidRowBlock D q R := ⟨hFeas.1, hRfree⟩
    exact ⟨q, R, hAll R hRblock⟩

/-- Claim 01.02.02.8（无可行情形）。 -/
theorem OPT_FIND_correct_top {n p r0 : ℕ} (D : SystemData n p r0)
    (_hrank0 : D.L0.rank = r0) (hopt : OPT D = ⊤) :
    ¬ ∃ q R, ValidRowBlock D q R := by
  classical
  rintro ⟨q, R, hR⟩
  have hRfeas : Feasible D q := by
    refine ⟨?_, ?_⟩
    · exact hR.1
    · exact ⟨R, hR.2⟩
  have hMem : ord (Matrix.fromRows D.L0 R) ∈ orderSpectrum D :=
    ⟨q - r0, R, hR.2, rfl⟩
  have hOPTle : OPT D ≤ (ord (Matrix.fromRows D.L0 R) : WithTop ℕ) := by
    unfold OPT
    exact minOfNatSet_le ⟨_, hMem⟩ hMem
  rw [hopt] at hOPTle
  exact WithTop.not_top_le_coe _ hOPTle

end Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.ProblemDecomposition
