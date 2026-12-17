import Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.R01_02_03_MonotonicityAndBinarySearch.Monotonicity

/-!
`Q1/Section01_ProblemDefinition/Subsection02_RowSlotProblems/R01_02_03_MonotonicityAndBinarySearch/BinarySearch.lean`

01.02.03 的窗口内 `MINDEC` 二分：通用单调谓词二分、端点查询与调用次数界，
以及接到 `DEC` 判定子程序时的正确性。
-/

namespace Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.MonotonicityAndBinarySearch

open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel
open Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.ProblemDecomposition

/-- 中点二分一步。 -/
def bisectStep (accept : ℕ → Bool) (lo hi : ℕ) : ℕ × ℕ :=
  let mid := (lo + hi) / 2
  if accept mid then (lo, mid) else (mid + 1, hi)

theorem midpoint_bounds {lo hi : ℕ} (h : lo < hi) :
    lo ≤ (lo + hi) / 2 ∧ (lo + hi) / 2 < hi := by omega

/-- 在闭区间内二分，记录内部查询次数。 -/
def bisect (accept : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, lo, _ => (lo, 0)
  | fuel + 1, lo, hi =>
    if lo < hi then
      let next := bisectStep accept lo hi
      let result := bisect accept fuel next.1 next.2
      (result.1, result.2 + 1)
    else (lo, 0)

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

/-- 先检查右端点，再在区间内二分。 -/
def boundedSearch (accept : ℕ → Bool) (fuel lo hi : ℕ) : Option ℕ × ℕ :=
  if hi < lo then (none, 0)
  else if accept hi then
    let result := bisect accept fuel lo hi
    (some result.1, result.2 + 1)
  else (none, 1)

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

/-- 燃料取区间长度的对数。 -/
def boundedBinarySearch (accept : ℕ → Bool) (lo hi : ℕ) : Option ℕ × ℕ :=
  boundedSearch accept (Nat.clog 2 (hi - lo + 1)) lo hi

theorem boundedBinarySearch_spec (accept : ℕ → Bool) (lo hi : ℕ)
    (hmono : ∀ {x y}, x ≤ y → accept x = true → accept y = true) :
    ((boundedBinarySearch accept lo hi).1 = none ↔
      ¬ ∃ x, lo ≤ x ∧ x ≤ hi ∧ accept x = true) ∧
    (∀ m, (boundedBinarySearch accept lo hi).1 = some m →
      lo ≤ m ∧ m ≤ hi ∧ accept m = true ∧
        ∀ x, lo ≤ x → x < m → accept x = false) ∧
    (boundedBinarySearch accept lo hi).2 ≤ Nat.clog 2 (hi - lo + 1) + 1 := by
  exact boundedSearch_spec accept _ lo hi hmono
    (lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_pow_clog (by decide) _))

/-- 对 `DEC` oracle 的窗口最小可行行数二分。 -/
def binarySearchMINDEC (accept : ℕ → Bool) (lo hi : ℕ) : Option ℕ × ℕ :=
  boundedBinarySearch accept lo hi

/-- Claim 01.02.03.5：窗口二分返回窗口内最小可行行数或失败，并给出调用次数界。 -/
theorem binarySearchMINDEC_spec {n p r0 : ℕ} (D : SystemData n p r0)
    (accept : ℕ → Bool) {lo hi : ℕ} (hlo : r0 ≤ lo)
    (haccept : ∀ q, accept q = true ↔ DEC D q) :
    ((binarySearchMINDEC accept lo hi).1 = none ↔
      ¬ ∃ q, lo ≤ q ∧ q ≤ hi ∧ DEC D q) ∧
    (∀ m, (binarySearchMINDEC accept lo hi).1 = some m →
      lo ≤ m ∧ m ≤ hi ∧ DEC D m ∧
        ∀ q, lo ≤ q → q < m → ¬ DEC D q) ∧
    (binarySearchMINDEC accept lo hi).2 ≤ Nat.clog 2 (hi - lo + 1) + 1 := by
  have hmono : ∀ {x y}, x ≤ y → accept x = true → accept y = true := by
    intro x y hxy hx
    have hx' : DEC D x := (haccept x).mp hx
    have hxr : r0 ≤ x := hx'.1
    exact (haccept y).mpr (DEC_saturation D hxr hx' (by omega))
  have hspec := boundedBinarySearch_spec accept lo hi hmono
  refine ⟨?_, ?_, hspec.2.2⟩
  · rw [binarySearchMINDEC]
    rw [hspec.1]
    constructor
    · intro h; rintro ⟨q, hqlo, hqhi, hq⟩
      exact h ⟨q, hqlo, hqhi, (haccept q).mpr hq⟩
    · intro h; intro hx
      obtain ⟨q, hqlo, hqhi, hq⟩ := hx
      exact h ⟨q, hqlo, hqhi, (haccept q).mp hq⟩
  · intro m hm
    have hm' := hspec.2.1 m (by simpa [binarySearchMINDEC] using hm)
    refine ⟨hm'.1, hm'.2.1, (haccept m).mp hm'.2.2.1, ?_⟩
    intro q hqlo hqm hq
    have hfalse : accept q = false := hm'.2.2.2 q hqlo hqm
    have htrue : accept q = true := (haccept q).mpr hq
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse

/-- 功能可观测时，最小可行行数不超过全局上界 `r₀ + n₀ - rank L₀`。 -/
theorem qMin_le_globalUpper_of_functionalObservable {n p r0 : ℕ}
    (D : SystemData n p r0) (hn : 1 ≤ n) (hobs : functionalObservable D) :
    qMin D ≤ (r0 + observableDim D.A D.C - D.L0.rank : WithTop ℕ) := by
  exact qMin_le_of_feasible D (exists_feasible_of_functionalObservable D hn hobs)

end Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.MonotonicityAndBinarySearch
