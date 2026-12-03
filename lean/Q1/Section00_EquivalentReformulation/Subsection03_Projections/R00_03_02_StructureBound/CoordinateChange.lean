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

end Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound
