import Mathlib

/-! 03.03.02 的证明起点。剩余步骤见同目录 TODO_LEAN.md。 -/

namespace Q1.Section03_ParametricComplexity.Subsection04_UnifiedComplexity.Existential

theorem threshold_iff_at_cap (P : ℕ → Prop) (cap : ℕ)
    (extend : ∀ i j, i ≤ j → P i → P j) :
    (∃ i ≤ cap, P i) ↔ P cap := by
  constructor
  · rintro ⟨i, hi, h⟩
    exact extend i cap hi h
  · exact fun h => ⟨cap, le_rfl, h⟩


/-- **MINDEC 的截断形式**：在单调性下，阈值问题的有限析取等价于
`min cap n` 处的单点判定。 -/
theorem mindec_iff_capped (P : ℕ → Prop) (r0 cap n : ℕ)
    (extend : ∀ i j, i ≤ j → P i → P j) :
    (∃ q, r0 ≤ q ∧ q ≤ min cap n ∧ P q) ↔
      r0 ≤ min cap n ∧ P (min cap n) := by
  constructor
  · rintro ⟨q, hq0, hqcap, hP⟩
    exact ⟨le_trans hq0 hqcap, extend q (min cap n) hqcap hP⟩
  · rintro ⟨h0, hP⟩
    exact ⟨min cap n, h0, le_rfl, hP⟩

end Q1.Section03_ParametricComplexity.Subsection04_UnifiedComplexity.Existential
