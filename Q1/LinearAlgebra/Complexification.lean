import Mathlib
import Q1.LinearAlgebra.Complexification.Definitions

/-!
# 实向量空间的复化：证明层

定义、标量作用与 `complexifySubmodule` 在 `Complexification.Definitions` 中；
这里保留复化维数与张成表示的证明。
-/

namespace Q1.LinearAlgebra

open Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace Complexification

/-- 复化的复维数等于原空间的实维数。 -/
theorem finrank_complexification [FiniteDimensional ℝ E] :
    finrank ℂ (E × E) = finrank ℝ E := by
  have h1 : finrank ℝ (E × E) = 2 * finrank ℝ E := by
    rw [Module.finrank_prod]
    omega
  have h2 : finrank ℝ ℂ * finrank ℂ (E × E) = finrank ℝ (E × E) :=
    Module.finrank_mul_finrank ℝ ℂ (E × E)
  rw [Complex.finrank_real_complex, h1] at h2
  omega


/-- 复化子空间的复维数等于原子空间的实维数。 -/
theorem finrank_complexifySubmodule [FiniteDimensional ℝ E] (W : Submodule ℝ E) :
    finrank ℂ (complexifySubmodule W) = finrank ℝ W := by
  have h : finrank ℂ (W × W) = finrank ℝ W := finrank_complexification (E := W)
  rw [← h]
  let e : complexifySubmodule W ≃ₗ[ℂ] (W × W) :=
    { toFun := fun p => (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
      invFun := fun q => ⟨(q.1.1, q.2.1), ⟨q.1.2, q.2.2⟩⟩
      left_inv := by intro p; rfl
      right_inv := by intro q; rfl
      map_add' := by intro p q; rfl
      map_smul' := by intro c p; rfl }
  exact LinearEquiv.finrank_eq e

/-- 复化子空间就是 `(w, 0)`（`w ∈ W`）的 `ℂ`-张成。 -/
theorem complexifySubmodule_eq_span (W : Submodule ℝ E) :
    complexifySubmodule W =
      Submodule.span ℂ ((fun w : E => ((w, (0 : E)) : E × E)) '' (W : Set E)) := by
  refine le_antisymm ?_ ?_
  · intro p hp
    have ha : ((p.1, (0 : E)) : E × E) ∈
        Submodule.span ℂ ((fun w : E => ((w, (0 : E)) : E × E)) '' (W : Set E)) :=
      Submodule.subset_span ⟨p.1, hp.1, rfl⟩
    have hb : ((p.2, (0 : E)) : E × E) ∈
        Submodule.span ℂ ((fun w : E => ((w, (0 : E)) : E × E)) '' (W : Set E)) :=
      Submodule.subset_span ⟨p.2, hp.2, rfl⟩
    have hsum : ((p.1, (0 : E)) : E × E) + Complex.I • ((p.2, (0 : E)) : E × E) = p := by
      refine Prod.ext ?_ ?_ <;> simp
    rw [← hsum]
    exact Submodule.add_mem _ ha (Submodule.smul_mem _ _ hb)
  · rw [Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨hw, W.zero_mem⟩

end Complexification

end Q1.LinearAlgebra
