import Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.R01_02_03_MonotonicityAndBinarySearch.Statements

namespace Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.MonotonicityAndBinarySearch

open Matrix
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel
open Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.ProblemDecomposition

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

end Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.MonotonicityAndBinarySearch
