import Mathlib

/-! 04.02.01 的证明起点。剩余步骤见同目录 TODO_LEAN.md。 -/

namespace Q1.Section04_MinimalOrder.Subsection02_SpectralBounds.SpectralBounds040201

theorem extension_lower_bound {a s t ω : ℕ} (h₁ : a ≤ ω) (h₂ : ω < s + t) :
    a + 1 - s ≤ t := by omega

end Q1.Section04_MinimalOrder.Subsection02_SpectralBounds.SpectralBounds040201
