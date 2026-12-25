import Mathlib

/-!
实向量空间的复化：`E × E`，`(x, y)` 表示 `x + i y`。只包含定义层。
-/

namespace Q1.LinearAlgebra

open Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- 复化：`E × E`，第二分量是虚部。 -/
abbrev Complexification (E : Type*) [AddCommGroup E] [Module ℝ E] := E × E

namespace Complexification

instance : SMul ℂ (E × E) where
  smul c p := (c.re • p.1 - c.im • p.2, c.im • p.1 + c.re • p.2)

@[simp] def smul_fst (c : ℂ) (p : E × E) :
    (c • p).1 = c.re • p.1 - c.im • p.2 := rfl

@[simp] def smul_snd (c : ℂ) (p : E × E) :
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

end Complexification

end Q1.LinearAlgebra
