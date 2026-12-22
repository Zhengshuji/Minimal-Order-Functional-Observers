import Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.R01_02_02_ProblemDecomposition.Statements

namespace Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.ProblemDecomposition

open Matrix
open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Tools.LinearAlgebra.Subsection02_Subspaces.Sandwich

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

end Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.ProblemDecomposition
