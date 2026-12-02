import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Rank
import Q1.Section00_EquivalentReformulation.Subsection01_Compression.R00_01_01_RankIdentity.Auxiliary

/-!
Formalization of the Main Theorem of 00.01.01: the rank identity.
-/

open Matrix

namespace Q1.Section00_EquivalentReformulation.Subsection01_Compression.RankIdentity

variable {K : Type*} [Field K]

/--
[Main Theorem] 秩恒等式（00.01.01）：`rank [P;M] = rank P + rank (M * N)`，
其中 `N` 的列张成 `ker P`。
-/

theorem rank_fromRows_eq_rank_add_rank_mul {m n p r : Type*}
    [Fintype m] [Fintype n] [Fintype p] [Fintype r]
    (P : Matrix m n K) (M : Matrix p n K) (N : Matrix n r K)
    (hN : N.mulVecLin.range = P.mulVecLin.ker) :
    (Matrix.fromRows P M).rank = P.rank + (M * N).rank := by
  classical
  rw [rank_fromRows_add_map]
  congr 1
  have hrange :
      (M * N).mulVecLin.range = Submodule.map M.mulVecLin P.mulVecLin.ker := by
    rw [Matrix.mulVecLin_mul, LinearMap.range_comp, hN]
  have hrank : (M * N).rank = Module.finrank K ↥((M * N).mulVecLin.range) := rfl
  rw [hrank, hrange]

end Q1.Section00_EquivalentReformulation.Subsection01_Compression.RankIdentity
