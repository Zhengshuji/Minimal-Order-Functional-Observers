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

end Complexification

end Q1.Tools
