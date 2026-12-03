import Mathlib

/-! 03.03.02 的证明起点。剩余步骤见同目录 TODO_LEAN.md。 -/

namespace Q1.Section03_ParametricComplexity.Subsection03_Parametric.Parametric030302

theorem threshold_iff_at_cap (P : ℕ → Prop) (cap : ℕ)
    (extend : ∀ i j, i ≤ j → P i → P j) :
    (∃ i ≤ cap, P i) ↔ P cap := by
  constructor
  · rintro ⟨i, hi, h⟩
    exact extend i cap hi h
  · exact fun h => ⟨cap, le_rfl, h⟩

end Q1.Section03_ParametricComplexity.Subsection03_Parametric.Parametric030302
