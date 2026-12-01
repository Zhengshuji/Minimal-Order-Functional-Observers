import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Rank
import Q1.Foundations.R00_01_01_RankIdentity.Auxiliary

/-!
`Q1/Foundations/R00_01_01_RankIdentity/Main.lean`

00.01.01 的正式入口：秩恒等式

  rank [P; M] = rank P + rank (M * N),   N 的列张成 ker P.

对应文档 `docs/成果/00.01.01_秩恒等式.md` 的结论 1。
-/

open Matrix

namespace Q1.Foundations.RankIdentity

variable {K : Type*} [Field K]

/-- 矩阵形式的中间步骤：`rank [P;M] = rank P + dim (M (ker P))`。 -/
theorem rank_fromRows_add_map {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (P : Matrix m n K) (M : Matrix p n K) :
    (Matrix.fromRows P M).rank =
      P.rank + Module.finrank K ↥(Submodule.map M.mulVecLin P.mulVecLin.ker) := by
  classical
  let e := sumArrowEquivProd (K := K) m p
  have hpair :
      e.toLinearMap.comp (Matrix.fromRows P M).mulVecLin =
        P.mulVecLin.prod M.mulVecLin := by
    refine LinearMap.ext ?_
    intro v
    apply Prod.ext <;> funext i <;>
      simp [e, sumArrowEquivProd, Matrix.fromRows_apply_inl,
        Matrix.fromRows_apply_inr, Matrix.mulVec]
  have hrange :
      (P.mulVecLin.prod M.mulVecLin).range =
        Submodule.map e.toLinearMap (Matrix.fromRows P M).mulVecLin.range := by
    rw [← hpair, LinearMap.range_comp]
  calc (Matrix.fromRows P M).rank
      = Module.finrank K ↥(Matrix.fromRows P M).mulVecLin.range := rfl
    _ = Module.finrank K ↥(P.mulVecLin.prod M.mulVecLin).range := by
        rw [hrange, LinearEquiv.finrank_map_eq]
    _ = P.rank + Module.finrank K ↥(Submodule.map M.mulVecLin P.mulVecLin.ker) := by
        simpa [Matrix.rank] using finrank_range_prod P.mulVecLin M.mulVecLin

/-- 若 `N` 的列逐点张成 `ker P`，则 `range N = ker P`。 -/
theorem range_mulVecLin_eq_ker_of_forall {m n r : Type*} [Fintype m] [Fintype n]
    [Fintype r] (P : Matrix m n K) (N : Matrix n r K)
    (hN : ∀ v : n → K, P.mulVec v = 0 ↔ ∃ w, N.mulVec w = v) :
    N.mulVecLin.range = P.mulVecLin.ker := by
  ext v
  simp only [LinearMap.mem_range, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  exact (hN v).symm

/-- **秩恒等式**（00.01.01 结论 1）：`rank [P;M] = rank P + rank (M * N)`。 -/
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

end Q1.Foundations.RankIdentity
