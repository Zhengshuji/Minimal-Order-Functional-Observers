import Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.R00_02_01_AttainablePairs.BasisChange

/-!
00.03.02 附注（坐标变换到 `S`）的代数核心：
右乘可逆矩阵 `Y_S` 保持行空间的秩，并把行空间协变地搬到新坐标。
`Y_S` 的具体构造与位长估计仍属算法层。
-/

namespace Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound

open Module LinearMap Matrix
open Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.AttainablePairs
open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion

variable {K : Type*} [Field K] {n k l : Type*}
  [Fintype n] [Fintype k] [Fintype l] [DecidableEq k]

/-- 右乘 `Y` 把行空间协变地搬到新坐标：`row(XY) = row(X)·Y`。 -/
theorem rowSpace_mul_eq_map (X : Matrix n k K) (Y : Matrix k l K) :
    rowSpace (X * Y) = (rowSpace X).map (rowMul Y) := by
  rw [rowSpace, rowSpace, Submodule.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨X i, ⟨i, rfl⟩, ?_⟩
    show rowMul Y (X i) = (X * Y) i
    funext j
    simp [rowMul, Matrix.mulVecLin, Matrix.vecMul, dotProduct, Matrix.mul_apply]
  · rintro ⟨x, ⟨i, rfl⟩, hx⟩
    refine ⟨i, ?_⟩
    rw [← hx]
    show (X * Y) i = rowMul Y (X i)
    funext j
    simp [rowMul, Matrix.mulVecLin, Matrix.vecMul, dotProduct, Matrix.mul_apply]

/-- 可逆换基保持行空间维数（坐标变换不改变秩）。 -/
theorem finrank_rowSpace_mul_isUnit (X : Matrix n k K) (Q : Matrix k k K)
    (hQ : IsUnit Q.det) :
    finrank K (rowSpace (X * Q)) = finrank K (rowSpace X) := by
  rw [rowSpace_mul_eq_map]
  exact LinearEquiv.finrank_map_eq (rowMulEquiv Q hQ) (rowSpace X)


/-- 由行向量空间的线性等价 `e` 得到的换基矩阵 `Y`（满足 `rowMul Y = e`）。 -/
noncomputable def matrixOfLinearEquiv (e : (k → K) ≃ₗ[K] (k → K)) :
    Matrix k k K :=
  (LinearMap.toMatrix' e.toLinearMap)ᵀ

/-- `matrixOfLinearEquiv e` 通过 `rowMul` 实现的正是 `e`。 -/
@[simp] theorem rowMul_matrixOfLinearEquiv (e : (k → K) ≃ₗ[K] (k → K)) :
    rowMul (matrixOfLinearEquiv e) = e.toLinearMap := by
  ext x
  simp [matrixOfLinearEquiv, rowMul]

/-- 用 `e` 的矩阵作 `Y_S` 时，行空间按 `e` 协变。 -/
theorem rowSpace_mul_matrixOfLinearEquiv (X : Matrix n k K)
    (e : (k → K) ≃ₗ[K] (k → K)) :
    rowSpace (X * matrixOfLinearEquiv e) = (rowSpace X).map e.toLinearMap := by
  rw [rowSpace_mul_eq_map, rowMul_matrixOfLinearEquiv]


/-- `matrixOfLinearEquiv e` 的行列式是可逆元。 -/
theorem isUnit_det_matrixOfLinearEquiv (e : (k → K) ≃ₗ[K] (k → K)) :
    IsUnit (matrixOfLinearEquiv e).det := by
  rw [matrixOfLinearEquiv, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
  rw [isUnit_iff_exists_inv]
  refine ⟨LinearMap.toMatrix' e.symm.toLinearMap, ?_⟩
  rw [← LinearMap.toMatrix'_comp]
  simp


/-- `matrixOfLinearEquiv e` 作为矩阵是单位。 -/
theorem isUnit_matrixOfLinearEquiv (e : (k → K) ≃ₗ[K] (k → K)) :
    IsUnit (matrixOfLinearEquiv e) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  exact isUnit_det_matrixOfLinearEquiv e

/-- `matrixOfLinearEquiv e` 给出的 `rowMulEquiv` 正是 `e`。 -/
theorem rowMulEquiv_matrixOfLinearEquiv (e : (k → K) ≃ₗ[K] (k → K)) :
    rowMulEquiv (matrixOfLinearEquiv e) (isUnit_det_matrixOfLinearEquiv e) = e := by
  ext x
  simp [rowMulEquiv, rowMul_matrixOfLinearEquiv]

end Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound
