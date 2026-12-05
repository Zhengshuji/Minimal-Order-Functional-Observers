import Mathlib

namespace Q1.Section06_Kronecker.Subsection01_GeometricReduction.RightBlockModel

variable {K : Type*} [Field K]

/-- `L_a` 模型块：前 `n` 个坐标之外为零的子空间。 -/
def modelChain (a n : ℕ) : Submodule K (Fin (a + 1) → K) where
  carrier := {x | ∀ i : Fin (a + 1), n ≤ i.val → x i = 0}
  zero_mem' := by intro i _; simp
  add_mem' := by
    intro x y hx hy i hi
    simp [hx i hi, hy i hi]
  smul_mem' := by
    intro c x hx i hi
    simp [hx i hi]

lemma mem_modelChain {a n : ℕ} {x : Fin (a + 1) → K} :
    x ∈ modelChain (K := K) a n ↔ ∀ i : Fin (a + 1), n ≤ i.val → x i = 0 :=
  Iff.rfl

lemma modelChain_mono (a : ℕ) : Monotone (modelChain (K := K) a) := by
  intro m n hmn x hx i hi
  exact hx i (le_trans hmn hi)

lemma modelChain_zero (a : ℕ) : modelChain (K := K) a 0 = ⊥ := by
  ext x
  rw [mem_modelChain, Submodule.mem_bot]
  constructor
  · intro h
    funext i
    exact h i (Nat.zero_le _)
  · intro h i _
    rw [h]
    simp

lemma modelChain_eq_top {a n : ℕ} (hn : a + 1 ≤ n) : modelChain (K := K) a n = ⊤ := by
  ext x
  rw [mem_modelChain]
  constructor
  · intro _; trivial
  · intro _ i hi
    exact absurd hi (by omega)

end Q1.Section06_Kronecker.Subsection01_GeometricReduction.RightBlockModel
