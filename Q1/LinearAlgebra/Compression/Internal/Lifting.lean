import Q1.LinearAlgebra.Compression.Definitions
import Q1.LinearAlgebra.RowCore.Basic

/-!
# 行空间因子化

行空间包含 `row Y ≤ row B` 时，`Y` 是 `B` 的左乘：存在 `X` 使 `X B = Y`。
这是 §3.9 提升公式的线性代数支撑。
-/

namespace Q1.LinearAlgebra.Compression

open Matrix
open Q1.LinearAlgebra.RowCore

/-- 行空间包含给出左乘因子。 -/
theorem exists_mul_eq_of_rowSpace_le {K : Type*} [Field K] {n m r : Type*}
    [Fintype n] [Fintype m] [Fintype r]
    (B : Matrix n m K) (Y : Matrix r m K) (h : rowSpace Y ≤ rowSpace B) :
    ∃ X : Matrix r n K, X * B = Y := by
  classical
  have hpre : ∀ i : r, ∃ u : n → K, Matrix.vecMul u B = Y i := by
    intro i
    exact (mem_rowSpace_iff_exists_vecMul B (Y i)).mp
      (h (Submodule.subset_span ⟨i, rfl⟩))
  choose u hu using hpre
  let X : Matrix r n K := fun i j => u i j
  refine ⟨X, ?_⟩
  ext i j
  rw [Matrix.mul_apply]
  have hsum : (∑ l, X i l * B l j) = Y i j := by
    simpa [Matrix.mulVecLin_apply, Matrix.vecMul, dotProduct, Matrix.mulVec,
      Matrix.transpose_apply] using congrFun (hu i) j
  exact hsum

end Q1.LinearAlgebra.Compression
