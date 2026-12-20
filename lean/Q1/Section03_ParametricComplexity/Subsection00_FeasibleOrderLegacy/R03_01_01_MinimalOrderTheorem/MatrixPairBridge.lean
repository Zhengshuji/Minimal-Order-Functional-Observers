import Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.R00_02_01_AttainablePairs.MatrixBridge
import Q1.Section00_EquivalentReformulation.Subsection03_Projections.R00_03_01_RowSpaceForm.Auxiliary

/-!
04.01.01：矩阵行空间 `row (rowPairMatrix N A)` 与行对空间
`pairRowSpace N (A*N)` 的桥接。
-/

namespace Q1.Section03_ParametricComplexity.Subsection00_FeasibleOrderLegacy.MinimalOrderTheorem

open Module LinearMap Matrix
open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion
open Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.AttainablePairs
open Q1.Section00_EquivalentReformulation.Subsection03_Projections.RowSpaceForm

variable {K : Type*} [Field K] {n k : ℕ}

/-- 把 `Fin k ⊕ Fin k` 上的向量拆成两个 `Fin k` 上的向量。 -/
noncomputable def splitEquiv :
    ((Fin k ⊕ Fin k) → K) ≃ₗ[K] ((Fin k → K) × (Fin k → K)) where
  toFun f := (fun i => f (Sum.inl i), fun i => f (Sum.inr i))
  invFun p := Sum.elim p.1 p.2
  left_inv f := by ext (i | i) <;> rfl
  right_inv p := by ext i <;> rfl
  map_add' f g := by ext i <;> rfl
  map_smul' c f := by ext i <;> rfl

/-- `row (rowPairMatrix N A)` 经 `splitEquiv` 后就是 `pairRowSpace N (A*N)`。 -/
theorem rowSpace_rowPairMatrix_map (N : Matrix (Fin n) (Fin k) K)
    (A : Matrix (Fin n) (Fin n) K) :
    (rowSpace (rowPairMatrix N A)).map splitEquiv.toLinearMap
      = pairRowSpace N (A * N) := by
  rw [rowSpace, Submodule.map_span, pairRowSpace]
  congr 1
  ext z
  constructor
  · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, by ext j <;> rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨rowPairMatrix N A i, ⟨i, rfl⟩, by ext j <;> rfl⟩


/-- 任意行块 `L` 乘 `rowPairMatrix N A` 后，行空间经拆分就是对应的行对空间。 -/
theorem rowSpace_mul_rowPairMatrix_map {ι : Type*} [Fintype ι]
    (L : Matrix ι (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K) :
    (rowSpace (L * rowPairMatrix N A)).map splitEquiv.toLinearMap
      = pairRowSpace (L * N) (L * (A * N)) := by
  rw [rowSpace, Submodule.map_span, pairRowSpace]
  congr 1
  ext z
  constructor
  · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, by ext j <;> simp [splitEquiv, rowPairMatrix, Matrix.mul_apply]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨(L * rowPairMatrix N A) i, ⟨i, rfl⟩, by
      ext j <;> simp [splitEquiv, rowPairMatrix, Matrix.mul_apply]⟩


/-- 与 `rowSpace_mul_rowPairMatrix_map` 相同，但把 `L*(A*N)` 写成 `(L*A)*N`。 -/
theorem rowSpace_mul_rowPairMatrix_map' {ι : Type*} [Fintype ι]
    (L : Matrix ι (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K) :
    (rowSpace (L * rowPairMatrix N A)).map splitEquiv.toLinearMap
      = pairRowSpace (L * N) ((L * A) * N) := by
  rw [rowSpace_mul_rowPairMatrix_map, Matrix.mul_assoc]

end Q1.Section03_ParametricComplexity.Subsection00_FeasibleOrderLegacy.MinimalOrderTheorem
