import Mathlib

/-! 06.03.03 的证明起点。剩余步骤见同目录 TODO_LEAN.md。 -/

namespace Q1.Section04_KroneckerDynamicProgramming.Subsection04_DynamicProgrammingAndRowSlot.BitComplexity

def bitBudget (constant dimension inputHeight : ℕ) : ℕ :=
  constant * dimension ^ 17 * inputHeight ^ 2

theorem budget_add (c₁ c₂ n h : ℕ) :
    bitBudget (c₁ + c₂) n h = bitBudget c₁ n h + bitBudget c₂ n h := by
  simp [bitBudget, add_mul]

theorem sum_calls_le (cost : List ℕ) (B : ℕ) (h : ∀ c ∈ cost, c ≤ B) :
    cost.sum ≤ cost.length * B := by
  induction cost with
  | nil => simp
  | cons c cs ih =>
    have hc := h c (by simp)
    have hs := ih (fun d hd => h d (List.mem_cons_of_mem c hd))
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem bitBudget_mono_input {c n h n' h' : ℕ} (hn : n ≤ n') (hh : h ≤ h') :
    bitBudget c n h ≤ bitBudget c n' h' :=
  Nat.mul_le_mul (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hn 17))
    (Nat.pow_le_pow_left hh 2)

theorem compose_with_output_budget {prep solve lift emit c₁ c₂ c₃ c₄ n h : ℕ}
    (hp : prep ≤ bitBudget c₁ n h) (hs : solve ≤ bitBudget c₂ n h)
    (hl : lift ≤ bitBudget c₃ n h) (he : emit ≤ bitBudget c₄ n h) :
    prep + solve + lift + emit ≤ bitBudget (c₁ + c₂ + c₃ + c₄) n h := by
  simp only [budget_add]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hp hs) hl) he

end Q1.Section04_KroneckerDynamicProgramming.Subsection04_DynamicProgrammingAndRowSlot.BitComplexity
