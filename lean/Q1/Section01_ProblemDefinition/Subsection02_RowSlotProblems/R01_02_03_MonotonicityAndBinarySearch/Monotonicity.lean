import Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.R01_02_02_ProblemDecomposition.Equivalence

/-!
`Q1/Section01_ProblemDefinition/Subsection02_RowSlotProblems/R01_02_03_MonotonicityAndBinarySearch/Monotonicity.lean`

01.02.03 的零自由行判据、行数单调性、饱和性与可行行数集合。
-/

namespace Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.MonotonicityAndBinarySearch

open Matrix
open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion
open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel
open Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.ProblemDecomposition

/-- 给自由行块补一行零行。 -/
def zeroPadRows {r n : ℕ} (R : Matrix (Fin r) (Fin n) ℝ) :
    Matrix (Fin (r + 1)) (Fin n) ℝ :=
  Matrix.of (fun i j => if h : (i : ℕ) < r then R ⟨i, h⟩ j else 0)

theorem rowSpace_zeroPadRows {r n : ℕ} (R : Matrix (Fin r) (Fin n) ℝ) :
    rowSpace (zeroPadRows R) = rowSpace R := by
  classical
  apply le_antisymm
  · rw [rowSpace, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change (zeroPadRows R) i ∈ rowSpace R
    by_cases h : (i : ℕ) < r
    · have hi : zeroPadRows R i = R ⟨i, h⟩ := by
        ext j
        simp [zeroPadRows, h]
      rw [hi]
      exact Submodule.subset_span ⟨⟨i, h⟩, rfl⟩
    · have hi : zeroPadRows R i = 0 := by
        ext j
        simp [zeroPadRows, h]
      rw [hi]
      exact Submodule.zero_mem _
  · rw [rowSpace, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hlt : (i : ℕ) < r + 1 := Nat.lt_succ_of_lt i.isLt
    have hi : zeroPadRows R ⟨i, hlt⟩ = R i := by
      ext j
      simp [zeroPadRows, i.isLt]
    change R i ∈ rowSpace (zeroPadRows R)
    rw [← hi]
    exact Submodule.subset_span ⟨⟨i, hlt⟩, rfl⟩

/-- 自由行数增加 1：补入一行零行不改变两条秩条件。 -/
theorem feasibleFree_succ {n p r0 : ℕ} (D : SystemData n p r0) {r : ℕ}
    (h : FeasibleFree D r) : FeasibleFree D (r + 1) := by
  classical
  obtain ⟨R, hR⟩ := h
  let R' := zeroPadRows R
  let L : Matrix (Fin r0 ⊕ Fin r) (Fin n) ℝ := Matrix.fromRows D.L0 R
  let L' : Matrix (Fin r0 ⊕ Fin (r + 1)) (Fin n) ℝ := Matrix.fromRows D.L0 R'
  have hRspace : rowSpace R' = rowSpace R := rowSpace_zeroPadRows R
  have hrow : rowSpace L' = rowSpace L := by
    dsimp [L, L']
    rw [rowSpace_fromRows, rowSpace_fromRows, hRspace]
  have hcondL : rankConditionA D.C D.A L ∧ rankConditionB D.C D.A L := by
    simpa [ValidRows, L] using hR
  have hcondL' : rankConditionA D.C D.A L' ∧ rankConditionB D.C D.A L' :=
    (rankConditions_congr_of_rowSpace_eq D.C D.A hrow.symm).mp hcondL
  refine ⟨R', ?_⟩
  simpa [ValidRows, L', R'] using hcondL'

/-- Claim 01.02.03.1：零自由行判据。 -/
theorem DEC_zeroFree {n p r0 : ℕ} (D : SystemData n p r0) :
    DEC D r0 ↔
      (rankConditionA D.C D.A D.L0 ∧ rankConditionB D.C D.A D.L0) := by
  classical
  have h0 : (0 : Matrix (Fin 0) (Fin n) ℝ) = 0 := rfl
  constructor
  · intro h
    have hfree : FeasibleFree D 0 := by
      simpa using h.2
    obtain ⟨R, hR⟩ := hfree
    have hR0 : R = 0 := Subsingleton.elim _ _
    subst R
    have hrow : rowSpace D.L0 = rowSpace (Matrix.fromRows D.L0 (0 : Matrix (Fin 0) (Fin n) ℝ)) := by
      rw [rowSpace_fromRows]
      simp [rowSpace_zero]
    have hcond : rankConditionA D.C D.A (Matrix.fromRows D.L0 (0 : Matrix (Fin 0) (Fin n) ℝ)) ∧
        rankConditionB D.C D.A (Matrix.fromRows D.L0 (0 : Matrix (Fin 0) (Fin n) ℝ)) := by
      simpa [ValidRows] using hR
    exact (rankConditions_congr_of_rowSpace_eq D.C D.A hrow).mpr hcond
  · intro hcond
    have hrow : rowSpace D.L0 = rowSpace (Matrix.fromRows D.L0 (0 : Matrix (Fin 0) (Fin n) ℝ)) := by
      rw [rowSpace_fromRows]
      simp [rowSpace_zero]
    have hcond' : rankConditionA D.C D.A (Matrix.fromRows D.L0 (0 : Matrix (Fin 0) (Fin n) ℝ)) ∧
        rankConditionB D.C D.A (Matrix.fromRows D.L0 (0 : Matrix (Fin 0) (Fin n) ℝ)) :=
      (rankConditions_congr_of_rowSpace_eq D.C D.A hrow).mp hcond
    have hfree : FeasibleFree D 0 :=
      ⟨0, by simpa [ValidRows] using hcond'⟩
    exact ⟨le_rfl, by simpa using hfree⟩

/-- Claim 01.02.03.2：行数单调性。 -/
theorem DEC_succ {n p r0 : ℕ} (D : SystemData n p r0) {q : ℕ}
    (hq : r0 ≤ q) (h : DEC D q) : DEC D (q + 1) := by
  rcases h with ⟨_, hfree⟩
  have hfree1 : FeasibleFree D ((q + 1) - r0) := by
    rw [show (q + 1) - r0 = (q - r0) + 1 by omega]
    exact feasibleFree_succ D (by simpa [Feasible] using hfree)
  exact ⟨by omega, hfree1⟩

/-- Claim 01.02.03.3：行数饱和性。 -/
theorem DEC_saturation {n p r0 : ℕ} (D : SystemData n p r0) {q0 q : ℕ}
    (hq0 : r0 ≤ q0) (h0 : DEC D q0) (hle : q0 ≤ q) : DEC D q := by
  induction q, hle using Nat.le_induction with
  | base => exact h0
  | succ k hk ih => exact DEC_succ D (by omega) ih

/-- 可行行数集合是首个可行行数的上射线。 -/
theorem slot_feasibleSet_eq_upperRay {n p r0 : ℕ} (D : SystemData n p r0)
    (h : ∃ q, Feasible D q) :
    feasibleRowCounts D = Set.Ici (firstFeasible D h) := by
  classical
  ext q
  constructor
  · intro hq
    have hle : firstFeasible D h ≤ q := by
      simpa [firstFeasible] using Nat.find_min' h hq
    exact hle
  · intro hq
    have hfirst : Feasible D (firstFeasible D h) := feasible_firstFeasible D h
    have hcond := DEC_saturation D hfirst.1 hfirst hq
    exact hcond

/-- Claim 01.02.03.4：可行行数集合的非空上射线与空集分支。 -/
theorem slot_feasibleSet_eq_upperRay_qMin {n p r0 : ℕ} (D : SystemData n p r0)
    (h : ∃ q, Feasible D q) :
    qMin D = (firstFeasible D h : WithTop ℕ) ∧
      feasibleRowCounts D = Set.Ici (firstFeasible D h) := by
  exact ⟨qMin_eq_find D h, slot_feasibleSet_eq_upperRay D h⟩

end Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.MonotonicityAndBinarySearch
