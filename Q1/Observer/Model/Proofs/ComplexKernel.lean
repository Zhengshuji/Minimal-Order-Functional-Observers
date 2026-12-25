import Mathlib
import Q1.LinearAlgebra.RowCore.Basic
import Q1.LinearAlgebra.RealComplexRank

/-!
# 实矩阵的核在复化后仍为核

若实矩阵 `N` 的列空间等于实矩阵 `P` 的核，则逐项把 `N,P` 映射到 `ℂ` 后，
列空间关系仍然成立。证明用 `RealComplexRank.rank_map_ofReal` 保持秩：
先由逐项复化得到包含关系，再比较复化核与像的维数。
-/

namespace Q1.Observer.Model

open Module Matrix

variable {p n k : ℕ}

/-- 实矩阵的核空间在复化后仍是核空间。 -/
theorem range_complexify_mulVecLin_eq_ker_complexify
    (N : Matrix (Fin n) (Fin k) ℝ) (P : Matrix (Fin p ⊕ Fin p) (Fin n) ℝ)
    (hN : N.mulVecLin.range = P.mulVecLin.ker) :
    (N.map (algebraMap ℝ ℂ)).mulVecLin.range =
      (P.map (algebraMap ℝ ℂ)).mulVecLin.ker := by
  have hsub : (N.map (algebraMap ℝ ℂ)).mulVecLin.range
      ≤ (P.map (algebraMap ℝ ℂ)).mulVecLin.ker := by
    rw [Matrix.range_mulVecLin, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    show (P.map (algebraMap ℝ ℂ)) *ᵥ (N.map (algebraMap ℝ ℂ)).col j = 0
    rw [Matrix.col_map]
    have hcol : N.col j ∈ N.mulVecLin.range := by
      rw [Matrix.range_mulVecLin]
      exact Submodule.subset_span ⟨j, rfl⟩
    have hker : N.col j ∈ P.mulVecLin.ker := by
      rw [← hN]
      exact hcol
    have hzero : P *ᵥ N.col j = 0 := hker
    funext i
    have hmap : ((P.map (algebraMap ℝ ℂ)) *ᵥ ((algebraMap ℝ ℂ) ∘ N.col j)) i = 0 := by
      rw [← RingHom.map_mulVec (algebraMap ℝ ℂ) P (N.col j), hzero]
      simp
    exact hmap
  have hdim_range : Module.finrank ℂ ↥((N.map (algebraMap ℝ ℂ)).mulVecLin.range) = N.rank := by
    rw [Matrix.range_mulVecLin, Matrix.finrank_span_range_col (N.map (algebraMap ℝ ℂ)),
      Q1.LinearAlgebra.RealComplexRank.rank_map_ofReal]
  have hdim_ker : Module.finrank ℂ ↥((P.map (algebraMap ℝ ℂ)).mulVecLin.ker) = N.rank := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (P.map (algebraMap ℝ ℂ)).mulVecLin
    have hrange : Module.finrank ℂ ↥((P.map (algebraMap ℝ ℂ)).mulVecLin.range)
        = (P.map (algebraMap ℝ ℂ)).rank := by
      rw [Matrix.range_mulVecLin, Matrix.finrank_span_range_col (P.map (algebraMap ℝ ℂ))]
    have hfn : Module.finrank ℂ (Fin n → ℂ) = n := by simp
    have hrank : (P.map (algebraMap ℝ ℂ)).rank = P.rank :=
      Q1.LinearAlgebra.RealComplexRank.rank_map_ofReal P
    rw [hrange, hfn] at hrn
    have hkerC : Module.finrank ℂ ↥((P.map (algebraMap ℝ ℂ)).mulVecLin.ker) = n - P.rank := by
      omega
    have hrnR := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
    have hrangeR : Module.finrank ℝ ↥(P.mulVecLin.range) = P.rank := by
      rw [Matrix.range_mulVecLin, Matrix.finrank_span_range_col P]
    have hfnR : Module.finrank ℝ (Fin n → ℝ) = n := by simp
    rw [hrangeR, hfnR] at hrnR
    have hkerR : Module.finrank ℝ ↥(P.mulVecLin.ker) = n - P.rank := by
      omega
    have hNrank : N.rank = Module.finrank ℝ ↥(P.mulVecLin.ker) := by
      rw [← hN, Matrix.range_mulVecLin, Matrix.finrank_span_range_col N]
    calc Module.finrank ℂ ↥((P.map (algebraMap ℝ ℂ)).mulVecLin.ker) = n - P.rank := hkerC
      _ = Module.finrank ℝ ↥(P.mulVecLin.ker) := hkerR.symm
      _ = N.rank := hNrank.symm
  exact Submodule.eq_of_le_of_finrank_eq hsub (by rw [hdim_range, hdim_ker])

end Q1.Observer.Model
