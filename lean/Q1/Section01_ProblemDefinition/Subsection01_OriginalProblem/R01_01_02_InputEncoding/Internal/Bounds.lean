import Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.R01_01_02_InputEncoding.Statements

namespace Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.InputEncoding

open Polynomial

/-- 有理条目的位长至少为 `1`。 -/
theorem one_le_bitsRat (q : ℚ) : 1 ≤ bitsRat q := by
  unfold bitsRat
  have hden : 1 ≤ q.den.size := Nat.size_pos.mpr q.den_pos
  omega

/-- 矩阵的最大分量位长不超过输入尺度。 -/
theorem bitsMatrix_entry_le_inputMaxBits {n p r0 : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (C : Matrix (Fin p) (Fin n) ℚ) (L0 : Matrix (Fin r0) (Fin n) ℚ) :
    BitsMatrix A ≤ inputMaxBits A C L0 ∧
      BitsMatrix C ≤ inputMaxBits A C L0 ∧
      BitsMatrix L0 ≤ inputMaxBits A C L0 := by
  unfold inputMaxBits
  exact ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

end Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.InputEncoding
