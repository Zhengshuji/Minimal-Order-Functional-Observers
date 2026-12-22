import Mathlib
import Q1.Tools.Complexification
import Q1.Tools.LinearAlgebra.RowSpace

/-!
`Q1/Tools/RealComplexRank.lean`

实矩阵经 `ℝ → ℂ` 逐项复化后秩不变（`rank_map_ofReal`）。

证明：`(n → ℂ) ≃ₗ[ℂ] (n → ℝ) × (n → ℝ)`（逐点取实部、虚部），行空间在该同构下的像
正是 `complexifySubmodule (rowSpace M)`；再用 `finrank_complexifySubmodule` 把复维数
换成实维数。全程不依赖任何 Result。
-/

namespace Q1.Tools.LinearAlgebra

open Module LinearMap

namespace RealComplexRank

variable {m n : Type*}

/-- `(n → ℂ) ≃ₗ[ℂ] (n → ℝ) × (n → ℝ)`：逐点实部与虚部，靶空间取复化模结构。 -/
noncomputable def phiEquiv (n : Type*) : (n → ℂ) ≃ₗ[ℂ] ((n → ℝ) × (n → ℝ)) where
  toFun z := (fun j => (z j).re, fun j => (z j).im)
  invFun p := fun j => (p.1 j : ℂ) + (p.2 j : ℂ) * Complex.I
  left_inv z := by
    funext j
    simp
  right_inv p := by
    refine Prod.ext ?_ ?_ <;> funext j <;> simp
  map_add' z w := by
    refine Prod.ext ?_ ?_ <;> funext j <;> simp
  map_smul' c z := by
    refine Prod.ext ?_ ?_ <;> funext j <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

/-- `phiEquiv` 的线性映射形式。 -/
noncomputable def phi (n : Type*) : (n → ℂ) →ₗ[ℂ] ((n → ℝ) × (n → ℝ)) :=
  (phiEquiv n).toLinearMap

@[simp] theorem phi_apply (z : n → ℂ) :
    phi n z = (fun j => (z j).re, fun j => (z j).im) := rfl

/-- 逐项复化把行的生成元送到 `(M i, 0)`。 -/
theorem phi_row_map {m n : Type*} [Fintype m] (M : Matrix m n ℝ) (i : m) :
    phi n ((M.map (algebraMap ℝ ℂ)) i) = (M i, (0 : n → ℝ)) := by
  refine Prod.ext ?_ ?_ <;> funext j <;> simp

open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion

/-- 行空间在 `phi` 下的像等于原行空间的复化子空间。 -/
theorem map_phi_rowSpace {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    Submodule.map (phi n) (rowSpace (M.map (algebraMap ℝ ℂ))) =
      Q1.Tools.Complexification.complexifySubmodule (rowSpace M) := by
  classical
  have hmap : Submodule.map (phi n) (rowSpace (M.map (algebraMap ℝ ℂ)))
      = Submodule.span ℂ (Set.range (fun i : m => ((M i, (0 : n → ℝ)) : (n → ℝ) × (n → ℝ)))) := by
    rw [rowSpace, Submodule.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, (phi_row_map M i).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, phi_row_map M i⟩
  rw [hmap, Q1.Tools.Complexification.complexifySubmodule_eq_span]
  -- 使 `(w, 0)` 落入 `ℂ`-张成的实数向量 `w` 构成一个 `ℝ`-子模，它包含 `range M`，
  -- 从而包含整个 `rowSpace M`
  let T : Submodule ℂ ((n → ℝ) × (n → ℝ)) :=
    Submodule.span ℂ (Set.range (fun i : m => ((M i, (0 : n → ℝ)) : (n → ℝ) × (n → ℝ))))
  let S : Submodule ℝ (n → ℝ) :=
    { carrier := {w | ((w, (0 : n → ℝ)) : (n → ℝ) × (n → ℝ)) ∈ T}
      zero_mem' := by
        change ((0 : n → ℝ), (0 : n → ℝ)) ∈ T
        exact Submodule.zero_mem T
      add_mem' := by
        intro a b ha hb
        change ((a + b, (0 : n → ℝ)) : (n → ℝ) × (n → ℝ)) ∈ T
        have h : ((a + b, (0 : n → ℝ)) : (n → ℝ) × (n → ℝ)) = (a, 0) + (b, 0) := by
          refine Prod.ext ?_ ?_ <;> simp
        rw [h]
        exact Submodule.add_mem _ ha hb
      smul_mem' := by
        intro r a ha
        have haT : ((a, (0 : n → ℝ)) : (n → ℝ) × (n → ℝ)) ∈ T := ha
        change ((r • a, (0 : n → ℝ)) : (n → ℝ) × (n → ℝ)) ∈ T
        have h : ((r • a, (0 : n → ℝ)) : (n → ℝ) × (n → ℝ))
            = (r : ℂ) • ((a, (0 : n → ℝ)) : (n → ℝ) × (n → ℝ)) := by
          refine Prod.ext ?_ ?_
          · show r • a = (r : ℂ).re • a - (r : ℂ).im • (0 : n → ℝ)
            simp
          · show (0 : n → ℝ) = (r : ℂ).im • a + (r : ℂ).re • (0 : n → ℝ)
            simp
        rw [h]
        exact T.smul_mem (r : ℂ) haT }
  have hrow : rowSpace M ≤ S := by
    rw [rowSpace]
    exact Submodule.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨i, rfl⟩)
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨M i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    exact hrow hw

/-- 实矩阵经逐项复化后秩不变。 -/
theorem rank_map_ofReal {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    (M.map (algebraMap ℝ ℂ)).rank = M.rank := by
  classical
  rw [rank_eq_finrank_rowSpace, rank_eq_finrank_rowSpace]
  have h1 : Module.finrank ℂ ↥(Submodule.map (phi n) (rowSpace (M.map (algebraMap ℝ ℂ))))
      = Module.finrank ℂ ↥(rowSpace (M.map (algebraMap ℝ ℂ))) :=
    LinearEquiv.finrank_map_eq (phiEquiv n) (rowSpace (M.map (algebraMap ℝ ℂ)))
  rw [map_phi_rowSpace M] at h1
  rw [← h1, Q1.Tools.Complexification.finrank_complexifySubmodule]

end RealComplexRank

end Q1.Tools.LinearAlgebra
