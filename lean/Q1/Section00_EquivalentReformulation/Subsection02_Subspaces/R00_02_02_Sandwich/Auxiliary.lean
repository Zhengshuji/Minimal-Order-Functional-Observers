import Q1.Section00_EquivalentReformulation.Subsection01_Compression.R00_01_02_CompressionCriterion.RowSpace

/-!
`Q1/Section00_EquivalentReformulation/Subsection02_Subspaces/R00_02_02_Sandwich/Auxiliary.lean`

00.02.02 的辅助层：右乘不放大行空间；给定一族自由行对的原像，可把它们
同时实现为一个 `R` 的压缩行。
-/

namespace Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.Sandwich

open Module LinearMap
open Matrix
open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion

variable {K : Type*} [Field K]

/-- [Lemma] 右乘 `M` 不放大行空间：`row (X M) ≤ row M`。 -/
theorem rowSpace_mul_le {p m n : Type*} [Fintype p] [Fintype m] [Fintype n]
    [DecidableEq m] (X : Matrix p m K) (M : Matrix m n K) :
    rowSpace (X * M) ≤ rowSpace M := by
  have h : ∀ i : p, Matrix.vecMulLinear M (X i) = (X * M) i := by
    intro i
    ext j
    rw [Matrix.vecMulLinear_apply, Matrix.vecMul_apply_eq_sum, Matrix.mul_apply]
  rw [rowSpace, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  show (X * M) i ∈ rowSpace M
  rw [← h i]
  exact range_le_rowSpace M ⟨X i, rfl⟩

/-- [Lemma] **一族可达行对的原像**：若每个 `w i` 都在 `row M` 里，则存在一个 `R`，
使 `(R * M) i = w i`。 -/
theorem exists_rows_mul_eq {t m n : Type*} [Fintype t] [Fintype m] [Fintype n]
    [DecidableEq m]
    (M : Matrix m n K) (w : t → (n → K)) (hw : ∀ i, w i ∈ rowSpace M) :
    ∃ R : Matrix t m K, ∀ i, (R * M) i = w i := by
  classical
  choose u hu using fun i => (mem_rowSpace_iff_exists_vecMul M (w i)).mp (hw i)
  refine ⟨Matrix.of u, fun i => ?_⟩
  have h1 : (Matrix.of u * M) i = Matrix.vecMul (u i) M := by
    ext j
    rw [Matrix.vecMul_apply_eq_sum, Matrix.mul_apply]
    rfl
  rw [h1]
  exact hu i

end Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.Sandwich
