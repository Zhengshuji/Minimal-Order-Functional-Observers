import Mathlib

/-! 04.03.01 的证明起点。剩余步骤见同目录 TODO_LEAN.md。 -/

namespace Q1.Section04_MinimalOrder.Subsection03_Construction.Construction040301

def bisectStep (accept : ℕ → Bool) (lo hi : ℕ) : ℕ × ℕ :=
  let mid := (lo + hi) / 2
  if accept mid then (lo, mid) else (mid + 1, hi)

theorem midpoint_bounds {lo hi : ℕ} (h : lo < hi) :
    lo ≤ (lo + hi) / 2 ∧ (lo + hi) / 2 < hi := by omega

end Q1.Section04_MinimalOrder.Subsection03_Construction.Construction040301
