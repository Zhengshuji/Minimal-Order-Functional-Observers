import Mathlib
import Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.R00_02_01_AttainablePairs.Auxiliary
import Q1.Tools.RowSpace

/-!
矩阵桥：抽象行对空间 `freePairSpace (Nᵀ.mulVecLin) ((A*N)ᵀ.mulVecLin)` 与具体矩阵
`row [N  AN]` 的行空间一致。
-/

namespace Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.AttainablePairs

open Module LinearMap Matrix
open Q1.Section00_EquivalentReformulation.Subsection01_Compression.RankIdentity

variable {K : Type*} [Field K]
variable {n k : Type*} [Fintype n] [Fintype k]

/-- 行对矩阵：第 `i` 行是 `(N i, (A * N) i)`，列指标为 `k ⊕ k`。 -/
def rowPairMatrix (N : Matrix n k K) (A : Matrix n n K) : Matrix n (k ⊕ k) K :=
  fun i => Sum.elim (N i) ((A * N) i)

/-- 行空间等于转置的列空间（`Mᵀ *ᵥ x` 的像）。 -/
theorem rowSpace_eq_range_transpose_mulVecLin (M : Matrix n k K) :
    Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion.rowSpace M
      = LinearMap.range M.transpose.mulVecLin := by
  rw [Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion.rowSpace]
  ext x
  rw [Submodule.mem_span_range_iff_exists_fun, LinearMap.mem_range]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, by
      funext j
      simp [Matrix.mulVecLin, Matrix.vecMul, dotProduct, Finset.sum_apply, mul_comm]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, by
      funext j
      simp [Matrix.mulVecLin, Matrix.vecMul, dotProduct, Finset.sum_apply, mul_comm]⟩

/-- 抽象行对空间 = 具体行对矩阵的行空间（经 `k ⊕ k → K ≃ (k → K) × (k → K)`）。 -/
theorem freePairSpace_eq_map_rowPairSpace (N : Matrix n k K) (A : Matrix n n K) :
    freePairSpace (N.transpose.mulVecLin) ((A * N).transpose.mulVecLin)
      = (Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion.rowSpace
          (rowPairMatrix N A)).map
          (LinearEquiv.sumArrowLequivProdArrow k k K K).toLinearMap := by
  rw [rowSpace_eq_range_transpose_mulVecLin]
  rw [freePairSpace]
  rw [← LinearMap.range_comp]
  have hmap : pairMap (N.transpose.mulVecLin) ((A * N).transpose.mulVecLin)
      = (LinearEquiv.sumArrowLequivProdArrow k k K K).toLinearMap.comp
          ((rowPairMatrix N A).transpose.mulVecLin) := by
    apply LinearMap.ext
    intro x
    apply Prod.ext
    · funext j
      simp [pairMap, Matrix.mulVecLin, Matrix.vecMul, dotProduct, rowPairMatrix, mul_comm]
    · funext j
      simp [pairMap, Matrix.mulVecLin, Matrix.vecMul, dotProduct, rowPairMatrix, Matrix.mul_apply, mul_comm]
  rw [hmap]


/-- **Claim 4（矩阵形式）**：换基 `N ↦ N * Q` 对应行对矩阵右乘分块对角矩阵
`diag(Q,Q)`，即 `T' = T · diag(Q,Q)`。 -/
theorem rowPairMatrix_basis_change (N : Matrix n k K) (A : Matrix n n K)
    (Q : Matrix k k K) :
    rowPairMatrix (N * Q) A
      = rowPairMatrix N A * Matrix.fromBlocks Q 0 0 Q := by
  ext i j
  rcases j with j | j
  · simp [rowPairMatrix, Matrix.mul_apply, Matrix.fromBlocks]
  · change (A * (N * Q)) i j = (rowPairMatrix N A * Matrix.fromBlocks Q 0 0 Q) i (Sum.inr j)
    rw [← Matrix.mul_assoc]
    simp [rowPairMatrix, Matrix.mul_apply, Matrix.fromBlocks]

end Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.AttainablePairs
