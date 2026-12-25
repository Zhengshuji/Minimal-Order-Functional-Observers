import Q1.LinearAlgebra.RowPair.Definitions
import Q1.LinearAlgebra.Compression.Definitions
import Q1.LinearAlgebra.RowCore.Basic

/-!
# 行对乘积空间与矩阵行空间的桥接

`pairMatrix N A = [N, A N]` 的行空间位于 `(Fin k ⊕ Fin k → K)`；
`pairRowSpace H HA` 位于乘积空间 `(Fin k → K) × (Fin k → K)`。
`splitEquiv` 把两列拆开；本文件证明两者的行空间在 `splitEquiv` 下对应。
-/

namespace Q1.LinearAlgebra.RowPair.Bridge

open Module LinearMap Matrix
open Q1.LinearAlgebra.RowCore
open Q1.LinearAlgebra.Compression

variable {K : Type*} [Field K]

/-- 把 `Fin k ⊕ Fin k` 上的向量拆成两个 `Fin k` 上的向量。 -/
noncomputable def splitEquiv {k : ℕ} :
    ((Fin k ⊕ Fin k) → K) ≃ₗ[K] ((Fin k → K) × (Fin k → K)) where
  toFun f := (fun i => f (Sum.inl i), fun i => f (Sum.inr i))
  invFun p := Sum.elim p.1 p.2
  left_inv f := by ext (i | i) <;> rfl
  right_inv p := by ext i <;> rfl
  map_add' f g := by ext i <;> rfl
  map_smul' c f := by ext i <;> rfl

/-- `row [N, A N]` 经拆分就是行对空间 `pairRowSpace N (A*N)`。 -/
theorem rowSpace_pairMatrix_map {n k : ℕ} (N : Matrix (Fin n) (Fin k) K)
    (A : Matrix (Fin n) (Fin n) K) :
    (rowSpace (pairMatrix N A)).map (splitEquiv (K := K) (k := k)).toLinearMap =
      pairRowSpace N (A * N) := by
  rw [rowSpace, Submodule.map_span]
  unfold pairRowSpace
  congr 1
  ext z
  constructor
  · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, by ext j <;> rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨pairMatrix N A i, ⟨i, rfl⟩, by ext j <;> rfl⟩

/-- 任意行块 `L` 乘 `[N, A N]` 后，行空间经拆分就是对应的行对空间。 -/
theorem rowSpace_mul_pairMatrix_map {ι : Type*} [Fintype ι]
    (L : Matrix ι (Fin n) K) (N : Matrix (Fin n) (Fin k) K)
    (A : Matrix (Fin n) (Fin n) K) :
    (rowSpace (L * pairMatrix N A)).map (splitEquiv (K := K) (k := k)).toLinearMap =
      pairRowSpace (L * N) (L * (A * N)) := by
  rw [rowSpace, Submodule.map_span]
  unfold pairRowSpace
  congr 1
  ext z
  constructor
  · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, by ext j <;> simp [splitEquiv, pairMatrix, Matrix.mul_apply]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨(L * pairMatrix N A) i, ⟨i, rfl⟩, by
      ext j <;> simp [splitEquiv, pairMatrix, Matrix.mul_apply]⟩

/-- 把 `L * (A * N)` 写成 `(L * A) * N` 的版本。 -/
theorem rowSpace_mul_pairMatrix_map' {ι : Type*} [Fintype ι]
    (L : Matrix ι (Fin n) K) (N : Matrix (Fin n) (Fin k) K)
    (A : Matrix (Fin n) (Fin n) K) :
    (rowSpace (L * pairMatrix N A)).map (splitEquiv (K := K) (k := k)).toLinearMap =
      pairRowSpace (L * N) ((L * A) * N) := by
  rw [rowSpace_mul_pairMatrix_map, Matrix.mul_assoc]

/-! 行对空间的映射互逆。 -/

theorem map_splitEquiv_symm_map_splitEquiv {k : ℕ}
    (W : Submodule K ((Fin k ⊕ Fin k) → K)) :
    (W.map (splitEquiv (K := K) (k := k)).toLinearMap).map
        (splitEquiv (K := K) (k := k)).symm.toLinearMap = W := by
  ext x
  simp only [Submodule.mem_map]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    simpa using hz
  · intro hx
    exact ⟨splitEquiv (K := K) (k := k) x, ⟨x, hx, rfl⟩, by simp⟩

theorem map_splitEquiv_map_splitEquiv_symm {k : ℕ}
    (W : Submodule K ((Fin k → K) × (Fin k → K))) :
    (W.map (splitEquiv (K := K) (k := k)).symm.toLinearMap).map
        (splitEquiv (K := K) (k := k)).toLinearMap = W := by
  ext x
  simp only [Submodule.mem_map]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    simpa using hz
  · intro hx
    exact ⟨(splitEquiv (K := K) (k := k)).symm x, ⟨x, hx, rfl⟩,
      by simp⟩

end Q1.LinearAlgebra.RowPair.Bridge
