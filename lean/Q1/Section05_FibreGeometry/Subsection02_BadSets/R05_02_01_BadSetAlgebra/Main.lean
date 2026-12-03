import Mathlib

/-! 05.02.01 的证明起点。剩余步骤见同目录 TODO_LEAN.md。 -/

namespace Q1.Section05_FibreGeometry.Subsection02_BadSets.BadSetAlgebra050201

theorem uniform_implies_pointwise {F K : Type*} (drops : F → K → Prop)
    (h : ∃ freq, ∀ y, drops y freq) : ∀ y, ∃ freq, drops y freq := by
  obtain ⟨freq, hfreq⟩ := h
  exact fun y => ⟨freq, hfreq y⟩

end Q1.Section05_FibreGeometry.Subsection02_BadSets.BadSetAlgebra050201
