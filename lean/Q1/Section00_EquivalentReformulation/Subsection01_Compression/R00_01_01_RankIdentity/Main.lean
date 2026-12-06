import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Rank
import Q1.Section00_EquivalentReformulation.Subsection01_Compression.R00_01_01_RankIdentity.Auxiliary
import Q1.Tools.RowSpace
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
Formalization of the Main Theorem of 00.01.01: the rank identity.
-/

open Matrix
open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion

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


/-- 点积对偶下，`(mulVecLin P).dualMap` 的值域对应转置矩阵的值域。 -/
lemma map_range_dualMap_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (P : Matrix m n K) :
    (LinearMap.range (Matrix.mulVecLin P).dualMap).map
      (dotProductEquiv K n).symm.toLinearMap = LinearMap.range (Matrix.mulVecLin Pᵀ) := by
  ext v
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    change φ ∈ LinearMap.range (Matrix.mulVecLin P).dualMap at hφ
    rw [LinearMap.mem_range] at hφ
    obtain ⟨ψ, rfl⟩ := hφ
    change (dotProductEquiv K n).symm ((Matrix.mulVecLin P).dualMap ψ) ∈
      LinearMap.range (Matrix.mulVecLin Pᵀ)
    rw [LinearMap.mem_range]
    refine ⟨(dotProductEquiv K m).symm ψ, ?_⟩
    ext x
    have h1 : (dotProductEquiv K n).symm ((Matrix.mulVecLin P).dualMap ψ) x =
        ψ (P.col x) := by
      simp [dotProductEquiv, LinearMap.dualMap_apply, Matrix.mulVec_single_one]
    rw [h1]
    have hcol : P.col x = ∑ i, P i x • (Pi.single i (1 : K) : m → K) := by
      ext j
      simp [Matrix.col_apply, Finset.sum_apply, Pi.single_apply]
    rw [hcol, map_sum]
    simp [dotProductEquiv, LinearMap.dualMap_apply, dotProduct, vecMul, mulVec,
      mul_comm, mul_left_comm, mul_assoc]
  · rintro ⟨u, rfl⟩
    refine ⟨(Matrix.mulVecLin P).dualMap ((dotProductEquiv K m) u), ⟨_, rfl⟩, ?_⟩
    ext x
    simp [dotProductEquiv, LinearMap.dualMap_apply, dotProduct, vecMul, mulVec]

/-- **00.01.01 Lemma 1**：点积对偶下，`ker P` 的零化子就是 `P` 的行空间。 -/
theorem ker_dualAnnihilator_eq_rowSpace {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (P : Matrix m n K) :
    (LinearMap.ker (Matrix.mulVecLin P)).dualAnnihilator.map
      (dotProductEquiv K n).symm.toLinearMap = rowSpace P := by
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker (Matrix.mulVecLin P)]
  rw [map_range_dualMap_dotProduct]
  rw [Matrix.range_mulVecLin]
  simp [rowSpace, Matrix.row, Matrix.col]

end Q1.Section00_EquivalentReformulation.Subsection01_Compression.RankIdentity
