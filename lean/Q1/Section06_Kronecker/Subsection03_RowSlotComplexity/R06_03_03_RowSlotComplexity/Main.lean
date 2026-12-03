import Mathlib

/-! 06.03.03 的证明起点。剩余步骤见同目录 TODO_LEAN.md。 -/

namespace Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.RowSlotComplexity060303

def bitBudget (constant dimension inputHeight : ℕ) : ℕ :=
  constant * dimension ^ 17 * inputHeight ^ 2

theorem budget_add (c₁ c₂ n h : ℕ) :
    bitBudget (c₁ + c₂) n h = bitBudget c₁ n h + bitBudget c₂ n h := by
  simp [bitBudget, add_mul]

end Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.RowSlotComplexity060303
