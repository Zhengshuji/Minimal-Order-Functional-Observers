import Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.R01_01_01_SystemModel.Internal.RowSpace

namespace Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel

open Matrix
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
variable {K : Type*} [Field K]

/-- 实数秩条件与复化矩阵上的原始秩条件相同（代数部分）。 -/
theorem rankConditionA_iff_complex {p n : ℕ} {qType : Type*} [Fintype qType]
    (C : Matrix (Fin p) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (L : Matrix qType (Fin n) ℝ) :
    rankConditionA C A L ↔
      rawAlgebraic (complexify C) (complexify C * complexify A)
        (complexify L) (complexify L * complexify A) := by
  unfold rankConditionA
  rw [complexify_mul C A, complexify_mul L A]

-- 01.01.01.2 · 用原定理检查独立陈述的完整类型。
example : rankConditionA_iff_complex_statement := @rankConditionA_iff_complex

/-- 实数秩条件与复化矩阵上的原始秩条件相同（谱部分）。 -/
theorem rankConditionB_iff_complex {p n : ℕ} {qType : Type*} [Fintype qType]
    (C : Matrix (Fin p) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (L : Matrix qType (Fin n) ℝ) :
    rankConditionB C A L ↔
      rawSpectral (complexify C) (complexify C * complexify A)
        (complexify L) (complexify L * complexify A) := by
  unfold rankConditionB
  rw [complexify_mul C A, complexify_mul L A]

-- 01.01.01.2 · 用原定理检查独立陈述的完整类型。
example : rankConditionB_iff_complex_statement := @rankConditionB_iff_complex

end Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel
