import Q1.LinearAlgebra.Compression.Statements
import Q1.LinearAlgebra.Compression.Internal.RowSpace
import Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion.Algebraic

/-! 02.01.01 §3.4–3.5 两条代数判据与因子化。 -/

namespace Q1.LinearAlgebra.Compression

open Matrix
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion

/-- 02.01.01.4：`(5a)` 的行空间形式。 -/
theorem rawAlgebraic_iff_rowSpace {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k]
    (C CA : Matrix p n ℂ) (L LA : Matrix q n ℂ) (N : Matrix n k ℂ)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker) :
    rawAlgebraic C CA L LA ↔ rowSpace (LA * N) ≤ rowSpace (L * N) :=
  Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion.rawAlgebraic_iff_rowSpace
    C CA L LA N hN

example : rawAlgebraic_iff_rowSpace_statement := @rawAlgebraic_iff_rowSpace

/-- 02.01.01.5：`(5a)` 等价于同一个方阵 `F` 的因子化。 -/
theorem rawAlgebraic_iff_exists_factor {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k] [DecidableEq q]
    (C CA : Matrix p n ℂ) (L LA : Matrix q n ℂ) (N : Matrix n k ℂ)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker) :
    rawAlgebraic C CA L LA ↔ ∃ F : Matrix q q ℂ, LA * N = F * (L * N) := by
  constructor
  · intro h
    exact Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion.exists_factor_of_rawAlgebraic
      C CA L LA N hN h
  · rintro ⟨F, hF⟩
    refine (rawAlgebraic_iff_rowSpace C CA L LA N hN).mpr ?_
    rw [hF]
    exact rowSpace_mul_le F (L * N)

example : rawAlgebraic_iff_exists_factor_statement := @rawAlgebraic_iff_exists_factor

/-- 因子化给出矩阵束分解 `P(λ) = (λI - F) H`。 -/
theorem pencil_eq_of_factor {q n k : Type*} [Fintype q] [Fintype n] [Fintype k]
    [DecidableEq q]
    (L : Matrix q n ℂ) (N : Matrix n k ℂ) (LA : Matrix q n ℂ) (F : Matrix q q ℂ)
    (hF : LA * N = F * (L * N)) (lam : ℂ) :
    pencil (L * N) (LA * N) lam = (lam • (1 : Matrix q q ℂ) - F) * (L * N) := by
  unfold pencil
  rw [hF, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]

end Q1.LinearAlgebra.Compression
