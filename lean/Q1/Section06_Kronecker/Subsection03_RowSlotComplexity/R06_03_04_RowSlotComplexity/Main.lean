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


/-- Restrict the returned order and its dependent witness to the input window. -/
def truncateWitness {Witness : ℕ → Type*} (n : ℕ)
    (result : Option (Sigma Witness)) : Option (Sigma Witness) :=
  result.bind (fun x => if x.1 ≤ n then some x else none)

theorem truncateWitness_some_iff {Witness : ℕ → Type*} (n : ℕ) (x y : Sigma Witness) :
    truncateWitness n (some x) = some y ↔ x.1 ≤ n ∧ x = y := by
  by_cases h : x.1 ≤ n <;> simp [truncateWitness, h]

theorem truncateWitness_order_commutes {Witness : ℕ → Type*} (n : ℕ) (s : Option (Sigma Witness)) :
    (truncateWitness n s).map Sigma.fst = truncateSlotMinimum n (s.map Sigma.fst) := by
  cases s with
  | none => rfl
  | some x => by_cases h : x.1 ≤ n <;> simp [truncateWitness, truncateSlotMinimum, h]

theorem truncateWitness_spec {Witness : ℕ → Type*} (P : ℕ → Prop) (good : ∀ q, Witness q → Prop)
    (n : ℕ) (s : Option (Sigma Witness))
    (correct : match s with
      | none => ∀ k, ¬ P k
      | some x => P x.1 ∧ good x.1 x.2 ∧ ∀ k, P k → x.1 ≤ k) :
    match truncateWitness n s with
    | none => ∀ k ≤ n, ¬ P k
    | some x => x.1 ≤ n ∧ P x.1 ∧ good x.1 x.2 ∧ ∀ k ≤ n, P k → x.1 ≤ k := by
  cases s with
  | none => exact fun k _ => correct k
  | some x =>
    by_cases h : x.1 ≤ n
    · simpa [truncateWitness, h] using
        (show x.1 ≤ n ∧ P x.1 ∧ good x.1 x.2 ∧ ∀ k ≤ n, P k → x.1 ≤ k from
          ⟨h, correct.1, correct.2.1, fun k _ => correct.2.2 k⟩)
    · simp only [truncateWitness, Option.bind_some, if_neg h]
      intro k hk hkP
      exact h ((correct.2.2 k hkP).trans hk)

end Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.RowSlotComplexity060304
