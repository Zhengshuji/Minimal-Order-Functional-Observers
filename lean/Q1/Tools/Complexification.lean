import Mathlib

/-!
实向量空间的复化：`E × E`，`(x, y)` 表示 `x + i y`。
-/

namespace Q1.Tools

open Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- 复化：`E × E`，第二分量是虚部。 -/
abbrev Complexification (E : Type*) [AddCommGroup E] [Module ℝ E] := E × E

namespace Complexification

instance : SMul ℂ (E × E) where
  smul c p := (c.re • p.1 - c.im • p.2, c.im • p.1 + c.re • p.2)

@[simp] theorem smul_fst (c : ℂ) (p : E × E) :
    (c • p).1 = c.re • p.1 - c.im • p.2 := rfl

@[simp] theorem smul_snd (c : ℂ) (p : E × E) :
    (c • p).2 = c.im • p.1 + c.re • p.2 := rfl

instance : Module ℂ (E × E) where
  smul := (· • ·)
  one_smul p := by
    ext <;> simp
  mul_smul c d p := by
    ext <;> simp [Complex.mul_re, Complex.mul_im, smul_sub, smul_add, smul_smul] <;> module
  smul_zero p := by
    ext <;> simp
  smul_add c p q := by
    ext <;> simp [smul_add] <;> module
  add_smul c d p := by
    ext <;> simp [add_smul] <;> module
  zero_smul p := by
    ext <;> simp


instance : IsScalarTower ℝ ℂ (E × E) where
  smul_assoc r c p := by
    ext <;> simp [smul_sub, smul_add, smul_smul, Complex.ofReal_re, Complex.ofReal_im]


/-- 实子空间 `W` 的复化：`W × W ⊆ E × E`，是 `ℂ`-子模。 -/
def complexifySubmodule (W : Submodule ℝ E) : Submodule ℂ (E × E) where
  carrier := {p | p.1 ∈ W ∧ p.2 ∈ W}
  zero_mem' := ⟨W.zero_mem, W.zero_mem⟩
  add_mem' := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨ha, hb⟩ ⟨hc, hd⟩
    exact ⟨W.add_mem ha hc, W.add_mem hb hd⟩
  smul_mem' := by
    rintro c ⟨a, b⟩ ⟨ha, hb⟩
    exact ⟨W.sub_mem (W.smul_mem c.re ha) (W.smul_mem c.im hb),
      W.add_mem (W.smul_mem c.im ha) (W.smul_mem c.re hb)⟩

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

end Q1.Tools
