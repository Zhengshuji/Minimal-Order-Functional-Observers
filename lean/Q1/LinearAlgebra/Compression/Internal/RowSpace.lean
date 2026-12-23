import Q1.LinearAlgebra.RowSpace.Actions

/-!
# 行空间乘法的包含

右乘矩阵不放大行空间。这里复用 Section 01 的
`Q1.LinearAlgebra.RowSpace.rowSpace_mul_eq_map`，避免在压缩判据中重复
行空间作用的证明。
-/

namespace Q1.LinearAlgebra.Compression

open Matrix
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion

/-- 右乘不放大行空间。 -/
theorem rowSpace_mul_le {K : Type*} [Field K] {p m n : Type*}
    [Fintype p] [Fintype m] [Fintype n] [DecidableEq m]
    (X : Matrix p m K) (M : Matrix m n K) :
    rowSpace (X * M) ≤ rowSpace M := by
  rw [Q1.LinearAlgebra.RowSpace.rowSpace_mul_eq_map]
  calc
    (rowSpace X).map (Matrix.vecMulLinear M)
        ≤ (⊤ : Submodule K (m → K)).map (Matrix.vecMulLinear M) :=
          Submodule.map_mono le_top
    _ = LinearMap.range (Matrix.vecMulLinear M) := by rw [Submodule.map_top]
    _ = rowSpace M := range_eq_rowSpace M

end Q1.LinearAlgebra.Compression
