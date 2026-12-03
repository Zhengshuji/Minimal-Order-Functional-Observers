import Mathlib

/-! 05.02.02 的证明起点。剩余步骤见同目录 TODO_LEAN.md。 -/

namespace Q1.Section05_FibreGeometry.Subsection02_BadSets.StratifiedClosure050202

theorem no_feasible_iff_subset {X : Type*} (compatible bad : Set X) :
    (¬ ∃ x ∈ compatible, x ∉ bad) ↔ compatible ⊆ bad := by
  classical
  constructor
  · intro h x hx
    by_contra hb
    exact h ⟨x, hx, hb⟩
  · rintro h ⟨x, hx, hb⟩
    exact hb (h hx)

end Q1.Section05_FibreGeometry.Subsection02_BadSets.StratifiedClosure050202
