import Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.R01_02_03_MonotonicityAndBinarySearch.Statements

namespace Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.MonotonicityAndBinarySearch

open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel
open Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.ProblemDecomposition

theorem midpoint_bounds {lo hi : ℕ} (h : lo < hi) :
    lo ≤ (lo + hi) / 2 ∧ (lo + hi) / 2 < hi := by omega

theorem bisect_calls_le (accept : ℕ → Bool) (fuel lo hi : ℕ) :
    (bisect accept fuel lo hi).2 ≤ fuel := by
  induction fuel generalizing lo hi with
  | zero => simp [bisect]
  | succ fuel ih =>
    by_cases h : lo < hi
    · simpa [bisect, h] using
        Nat.succ_le_succ (ih (bisectStep accept lo hi).1 (bisectStep accept lo hi).2)
    · simp [bisect, h]

/-- 区间长度小于 `2^fuel` 时，二分找到单调谓词的阈值。 -/
theorem bisect_eq_threshold (accept : ℕ → Bool) (fuel lo hi m : ℕ)
    (hlo : lo ≤ m) (hhi : m ≤ hi) (hbudget : hi - lo < 2 ^ fuel)
    (hcut : ∀ x, lo ≤ x → x ≤ hi → (accept x = true ↔ m ≤ x)) :
    (bisect accept fuel lo hi).1 = m := by
  induction fuel generalizing lo hi with
  | zero =>
    simp only [pow_zero] at hbudget
    simp [bisect, show lo = m by omega]
  | succ fuel ih =>
    by_cases h : lo < hi
    · obtain ⟨hmlo, hmhi⟩ := midpoint_bounds h
      rw [pow_succ] at hbudget
      cases he : accept ((lo + hi) / 2) with
      | false =>
        have hm : (lo + hi) / 2 < m := by
          have hc := hcut _ hmlo hmhi.le
          simp [he] at hc
          exact hc
        simpa [bisect, h, bisectStep, he] using
          ih ((lo + hi) / 2 + 1) hi (by omega) hhi (by omega)
            (fun x hx hy => hcut x (by omega) hy)
      | true =>
        have hm := (hcut _ hmlo hmhi.le).mp he
        simpa [bisect, h, bisectStep, he] using
          ih lo ((lo + hi) / 2) hlo hm (by omega)
            (fun x hx hy => hcut x hx (by omega))
    · rw [bisect, ite_eq_right h]
      exact le_antisymm hlo (by omega)

theorem boundedSearch_spec (accept : ℕ → Bool) (fuel lo hi : ℕ)
    (hmono : ∀ {x y}, x ≤ y → accept x = true → accept y = true)
    (hbudget : hi - lo < 2 ^ fuel) :
    ((boundedSearch accept fuel lo hi).1 = none ↔
      ¬ ∃ x, lo ≤ x ∧ x ≤ hi ∧ accept x = true) ∧
    (∀ m, (boundedSearch accept fuel lo hi).1 = some m →
      lo ≤ m ∧ m ≤ hi ∧ accept m = true ∧
        ∀ x, lo ≤ x → x < m → accept x = false) ∧
    (boundedSearch accept fuel lo hi).2 ≤ fuel + 1 := by
  by_cases hrange : hi < lo
  · simp only [boundedSearch, ite_eq_left hrange]
    exact ⟨⟨fun _ ⟨x, hx, hy, _⟩ => by omega, fun _ => trivial⟩,
      fun _ h => by contradiction, Nat.zero_le _⟩
  · cases he : accept hi with
    | false =>
      simp only [boundedSearch, ite_eq_right hrange, he, Bool.false_eq_true, ite_false]
      exact ⟨⟨fun _ ⟨x, _, hx, ha⟩ => by simpa [he] using hmono hx ha, fun _ => trivial⟩,
        fun _ h => by contradiction, by omega⟩
    | true =>
      classical
      let p := fun x => lo ≤ x ∧ x ≤ hi ∧ accept x = true
      have hex : ∃ x, p x := ⟨hi, by omega, le_rfl, he⟩
      let m := Nat.find hex
      have hm : p m := Nat.find_spec hex
      have hcut : ∀ x, lo ≤ x → x ≤ hi → (accept x = true ↔ m ≤ x) := by
        intro x hx hy
        exact ⟨fun ha => Nat.find_min' hex ⟨hx, hy, ha⟩,
          fun h => hmono h hm.2.2⟩
      have hb := bisect_eq_threshold accept fuel lo hi m hm.1 hm.2.1 hbudget hcut
      simp only [boundedSearch, ite_eq_right hrange, he, ite_true, hb]
      refine ⟨by simp [hex, p], ?_, Nat.succ_le_succ (bisect_calls_le accept fuel lo hi)⟩
      intro x hx
      have hxm : m = x := Option.some.inj hx
      subst x
      refine ⟨hm.1, hm.2.1, hm.2.2, ?_⟩
      intro x hx hxm
      cases ha : accept x with
      | false => rfl
      | true =>
        have hle := (hcut x hx (by omega)).mp ha
        omega

end Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.MonotonicityAndBinarySearch
