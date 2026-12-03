import Mathlib

/-! 06.03.04 的证明起点。剩余步骤见同目录 TODO_LEAN.md。 -/

namespace Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.RowSlotComplexity060304

def truncateSlotMinimum (n : ℕ) (slot : Option ℕ) : Option ℕ :=
  slot.bind fun q => if q ≤ n then some q else none

theorem truncate_some_iff (n q m : ℕ) :
    truncateSlotMinimum n (some q) = some m ↔ q ≤ n ∧ q = m := by
  by_cases h : q ≤ n <;> simp [truncateSlotMinimum, h]

/-- If the unbounded slot solver returns the least feasible order (or certifies emptiness),
truncation returns exactly the least feasible order in the original range. -/
theorem truncate_minimum_spec (P : ℕ → Prop) (n : ℕ) (slot : Option ℕ)
    (correct : match slot with
      | none => ∀ k, ¬ P k
      | some q => P q ∧ ∀ k, P k → q ≤ k) :
    match truncateSlotMinimum n slot with
    | none => ∀ k ≤ n, ¬ P k
    | some q => q ≤ n ∧ P q ∧ ∀ k ≤ n, P k → q ≤ k := by
  cases slot with
  | none => exact fun k _ => correct k
  | some q =>
    change P q ∧ (∀ k, P k → q ≤ k) at correct
    by_cases h : q ≤ n
    · simpa [truncateSlotMinimum, h] using
        (show q ≤ n ∧ P q ∧ ∀ k ≤ n, P k → q ≤ k from
          ⟨h, correct.1, fun k _ hk => correct.2 k hk⟩)
    · simp only [truncateSlotMinimum, Option.bind_some, if_neg h]
      intro k hkn hk
      exact h (le_trans (correct.2 k hk) hkn)


end Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.RowSlotComplexity060304
