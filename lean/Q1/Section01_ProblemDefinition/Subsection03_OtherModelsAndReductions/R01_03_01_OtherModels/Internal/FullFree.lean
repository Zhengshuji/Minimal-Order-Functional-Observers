import Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.R01_03_01_OtherModels.Statements

namespace Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.OtherModels

open Matrix
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel

/-- 零行矩阵满足两条秩条件。 -/
theorem rankConditions_zero {n p : ℕ} (C : Matrix (Fin p) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    rankConditionA C A (0 : Matrix (Fin 0) (Fin n) ℝ) ∧
      rankConditionB C A (0 : Matrix (Fin 0) (Fin n) ℝ) := by
  rw [rankConditionA_iff_complex, rankConditionB_iff_complex]
  have hzero : complexify (0 : Matrix (Fin 0) (Fin n) ℝ) =
      (0 : Matrix (Fin 0) (Fin n) ℂ) := Subsingleton.elim _ _
  constructor
  · have hraw : rawAlgebraic (complexify C) (complexify C * complexify A)
        (0 : Matrix (Fin 0) (Fin n) ℂ) (0 : Matrix (Fin 0) (Fin n) ℂ) := by
      unfold rawAlgebraic
      simp [rank_fromRows_zero_left]
    simpa [hzero] using hraw
  · have hraw : rawSpectral (complexify C) (complexify C * complexify A)
        (0 : Matrix (Fin 0) (Fin n) ℂ) (0 : Matrix (Fin 0) (Fin n) ℂ) := by
      unfold rawSpectral
      intro z
      simp [rank_fromRows_zero_left]
    simpa [hzero] using hraw

end Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.OtherModels
