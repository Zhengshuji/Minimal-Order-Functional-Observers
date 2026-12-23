import Q1.LinearAlgebra.Compression.Definitions
import Q1.Tools.LinearAlgebra.RowSpace
import Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs.MatrixBridge

/-!
# 行空间因子化

行空间包含 `row Y ≤ row B` 时，`Y` 是 `B` 的左乘：存在 `X` 使 `X B = Y`。
这是 §3.9 提升公式的线性代数支撑。
-/

namespace Q1.LinearAlgebra.Compression

open Matrix
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion

/-- 行空间包含给出左乘因子。 -/
theorem exists_mul_eq_of_rowSpace_le {K : Type*} [Field K] {n m r : Type*}
    [Fintype n] [Fintype m] [Fintype r]
    (B : Matrix n m K) (Y : Matrix r m K) (h : rowSpace Y ≤ rowSpace B) :
    ∃ X : Matrix r n K, X * B = Y := by
  classical
  have hpre : ∀ i : r, Y i ∈ Set.range B.transpose.mulVecLin := by
    intro i
    have hmem : Y i ∈ rowSpace B := h (Submodule.subset_span ⟨i, rfl⟩)
    rwa [Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs.rowSpace_eq_range_transpose_mulVecLin] at hmem
  choose u hu using hpre
  let X : Matrix r n K := fun i => u i
  refine ⟨X, ?_⟩
  ext i j
  have hsum : (∑ l, u i l * B l j) = Y i j := by
    simpa [Matrix.mulVecLin_apply, Matrix.vecMul, dotProduct, Matrix.mulVec,
      Matrix.transpose_apply] using congrFun (hu i) j
  rw [Matrix.mul_apply]
  change (∑ l, u i l * B l j) = Y i j
  exact hsum

end Q1.LinearAlgebra.Compression
