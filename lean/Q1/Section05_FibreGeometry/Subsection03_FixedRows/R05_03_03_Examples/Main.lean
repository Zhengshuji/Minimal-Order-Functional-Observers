import Mathlib

/-! 05.03.03 的证明起点。剩余步骤见同目录 TODO_LEAN.md。 -/

namespace Q1.Section05_FibreGeometry.Subsection03_FixedRows.Examples050303

theorem example25_no_common_root {y₁ y₂ : ℂ} (h : y₁ ≠ y₂) :
    ¬ ∃ z : ℂ, z - y₁ = 0 ∧ z - y₂ = 0 := by
  rintro ⟨z, h₁, h₂⟩
  exact h ((sub_eq_zero.mp h₁).symm.trans (sub_eq_zero.mp h₂))

end Q1.Section05_FibreGeometry.Subsection03_FixedRows.Examples050303
