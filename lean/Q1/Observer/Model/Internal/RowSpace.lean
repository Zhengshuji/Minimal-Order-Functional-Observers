import Q1.LinearAlgebra.RowSpace.Actions
import Q1.Tools.LinearAlgebra.Subsection02_Subspaces.Sandwich.Main
import Q1.Observer.Model.Statements

namespace Q1.Observer.Model

open Matrix
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
variable {K : Type*} [Field K]

export Q1.LinearAlgebra.RowSpace (rowSpace_zero
  rowSpace_fromRows_zero
  rank_fromRows_zero
  fromRows_zero_mul
  fromRows_smul
  fromRows_sub
  fromRows_zero_pencil
  row_mul_eq_vecMul
  rowSpace_mul_eq_map
  rowSpace_pencil_eq_map
  rowSpace_mul_congr
  rowSpace_pencil_congr)

/-- $(5a)$ 的行空间形式（带尾部块）。 -/
theorem rawAlgebraic_iff_rowSpace {q d n : Type*} [Fintype q] [Fintype d] [Fintype n]
    (L : Matrix q n K) (A : Matrix n n K) (D : Matrix d n K) :
    (Matrix.rank (Matrix.fromRows (L * A) (Matrix.fromRows L D))
        = Matrix.rank (Matrix.fromRows L D))
      ↔ rowSpace (L * A) ≤ rowSpace L ⊔ rowSpace D := by
  rw [rank_fromRows_eq_rank_iff, rowSpace_fromRows]

/-- $(5b)$ 的行空间形式：两侧都含尾部块。 -/
theorem rawSpectral_iff_finrank {q d n : Type*} [Fintype q] [Fintype d] [Fintype n]
    (L : Matrix q n K) (A : Matrix n n K) (D : Matrix d n K) :
    (∀ z : K, Matrix.rank (Matrix.fromRows (z • L - L * A) D)
        = Matrix.rank (Matrix.fromRows L D))
      ↔ ∀ z : K, Module.finrank K ↥(rowSpace (z • L - L * A) ⊔ rowSpace D)
          = Module.finrank K ↥(rowSpace L ⊔ rowSpace D) := by
  constructor
  · intro h z
    rw [← rowSpace_fromRows (z • L - L * A) D, ← rowSpace_fromRows L D,
      ← rank_eq_finrank_rowSpace (Matrix.fromRows (z • L - L * A) D),
      ← rank_eq_finrank_rowSpace (Matrix.fromRows L D)]
    exact h z
  · intro h z
    have hz := h z
    rw [← rowSpace_fromRows (z • L - L * A) D, ← rowSpace_fromRows L D,
      ← rank_eq_finrank_rowSpace (Matrix.fromRows (z • L - L * A) D),
      ← rank_eq_finrank_rowSpace (Matrix.fromRows L D)] at hz
    exact hz

/-- 两条秩条件只依赖三个行空间。 -/
theorem rawConditions_congr {q q' d n : Type*} [Fintype q] [Fintype q']
    [Fintype d] [Fintype n]
    {L : Matrix q n K} {L' : Matrix q' n K} {A : Matrix n n K} {D : Matrix d n K}
    (hL : rowSpace L = rowSpace L')
    (hLA : rowSpace (L * A) = rowSpace (L' * A))
    (hpen : ∀ z : K, rowSpace (z • L - L * A)
      = rowSpace (z • L' - L' * A)) :
    ((Matrix.rank (Matrix.fromRows (L * A) (Matrix.fromRows L D))
        = Matrix.rank (Matrix.fromRows L D))
      ∧ (∀ z : K, Matrix.rank (Matrix.fromRows (z • L - L * A) D)
          = Matrix.rank (Matrix.fromRows L D)))
      ↔ ((Matrix.rank (Matrix.fromRows (L' * A) (Matrix.fromRows L' D))
        = Matrix.rank (Matrix.fromRows L' D))
      ∧ (∀ z : K, Matrix.rank (Matrix.fromRows (z • L' - L' * A) D)
          = Matrix.rank (Matrix.fromRows L' D))) := by
  rw [rawAlgebraic_iff_rowSpace L A D, rawAlgebraic_iff_rowSpace L' A D,
    rawSpectral_iff_finrank L A D, rawSpectral_iff_finrank L' A D]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [← hLA, ← hL]
      exact h1
    · intro z
      rw [← hpen z, ← hL]
      exact h2 z
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [hLA, hL]
      exact h1
    · intro z
      rw [hpen z, hL]
      exact h2 z

/-- 复化与矩阵乘积相容。 -/
theorem complexify_mul {m : Type*} {n : ℕ} (M : Matrix m (Fin n) ℝ)
    (N : Matrix (Fin n) (Fin n) ℝ) :
    complexify (M * N) = complexify M * complexify N := by
  ext i j
  simp [complexify, Matrix.mul_apply, map_sum, map_mul]

end Q1.Observer.Model
