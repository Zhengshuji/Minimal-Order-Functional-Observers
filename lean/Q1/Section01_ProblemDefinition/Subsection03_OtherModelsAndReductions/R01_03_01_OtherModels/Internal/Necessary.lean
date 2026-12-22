import Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.R01_03_01_OtherModels.Statements

namespace Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.OtherModels

open Matrix
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel

/-- 三层行堆叠的秩不超过前两层与第三层的秩之和。 -/
theorem rank_fromRows_three_le {p r0 r n : ℕ}
    (C : Matrix (Fin p) (Fin n) ℝ) (L0 : Matrix (Fin r0) (Fin n) ℝ)
    (R : Matrix (Fin r) (Fin n) ℝ) :
    (Matrix.fromRows C (Matrix.fromRows L0 R)).rank ≤
      (Matrix.fromRows C L0).rank + R.rank := by
  rw [rank_eq_finrank_rowSpace, rank_eq_finrank_rowSpace, rank_eq_finrank_rowSpace,
    rowSpace_fromRows, rowSpace_fromRows, rowSpace_fromRows, ← sup_assoc]
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (rowSpace C ⊔ rowSpace L0) (rowSpace R)
  have hinf : Module.finrank ℝ
      ↥((rowSpace C ⊔ rowSpace L0) ⊓ rowSpace R) ≤ Module.finrank ℝ ↥(rowSpace R) :=
    Submodule.finrank_mono inf_le_right
  omega

end Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.OtherModels
