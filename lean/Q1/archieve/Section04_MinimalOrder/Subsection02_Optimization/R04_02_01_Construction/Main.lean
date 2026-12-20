import Q1.Section03_ParametricComplexity.Subsection00_FeasibleOrderLegacy.R03_01_01_MinimalOrderTheorem.Main
import Q1.Tools.RowSpace
import Mathlib

/-! 04.03.01 的二分搜索及查询账本。 -/

namespace Q1.Section04_MinimalOrder.Subsection02_Optimization.Construction

def bisectStep (accept : ℕ → Bool) (lo hi : ℕ) : ℕ × ℕ :=
  let mid := (lo + hi) / 2
  if accept mid then (lo, mid) else (mid + 1, hi)

theorem midpoint_bounds {lo hi : ℕ} (h : lo < hi) :
    lo ≤ (lo + hi) / 2 ∧ (lo + hi) / 2 < hi := by omega

/-- Search a closed interval, recording the number of interior queries. -/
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

/-- An interval shorter than `2^fuel` locates its threshold within that budget. -/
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

/-- `hi` is the only endpoint query. The returned count includes that query. -/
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
        exact ⟨fun ha => Nat.find_min' hex ⟨hx, hy, ha⟩, fun h => hmono h hm.2.2⟩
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
        have := (hcut x hx (by omega)).mp ha
        omega

/-- Bounded search with a fuel budget logarithmic in the interval length. -/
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

/-- For the the earlier decision-side manuscriptI window the query bound depends only on `ℓ`. -/
theorem boundedBinarySearch_calls_le_of_cap (accept : ℕ → Bool) {lo hi ℓ : ℕ}
    (hhi : hi ≤ 2 * ℓ) :
    (boundedBinarySearch accept lo hi).2 ≤ Nat.clog 2 (2 * ℓ + 1) + 1 := by
  have h₁ : (boundedSearch accept (Nat.clog 2 (hi - lo + 1)) lo hi).2 ≤
      Nat.clog 2 (hi - lo + 1) + 1 := by
    unfold boundedSearch
    split
    · simp
    · split
      · exact Nat.succ_le_succ (bisect_calls_le accept _ lo hi)
      · omega
  exact h₁.trans (Nat.succ_le_succ (Nat.clog_mono_right 2 (by omega)))


open Q1.Section03_ParametricComplexity.Subsection00_FeasibleOrderLegacy.MinimalOrderTheorem

/-- 把 `DEC` 窗口接入二分搜索：在 `qMin ≤ n` 时返回 `qMin`。 -/
theorem boundedBinarySearch_qMin {p r0 n : ℕ}
    (C : Matrix (Fin p) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (L0 : Matrix (Fin r0) (Fin n) ℝ) (h : ∃ r, DEC C A L0 r)
    [DecidablePred (fun q : ℕ => DEC C A L0 (q - r0))]
    (hq : qMin C A L0 h ≤ n) :
    (boundedBinarySearch (fun q => decide (DEC C A L0 (q - r0))) r0 n).1
      = some (qMin C A L0 h) := by
  classical
  let accept : ℕ → Bool := fun q => decide (DEC C A L0 (q - r0))
  have haccept : ∀ q, accept q = true ↔ DEC C A L0 (q - r0) := by
    intro q
    dsimp [accept]
    exact decide_eq_true_iff
  have hmono : ∀ {x y}, x ≤ y → accept x = true → accept y = true := by
    intro x y hxy hx
    have hx' : DEC C A L0 (x - r0) := (haccept x).mp hx
    exact (haccept y).mpr (DEC_of_le C A L0 (Nat.sub_le_sub_right hxy r0) hx')
  have htrue : accept (qMin C A L0 h) = true := by
    exact (haccept _).mpr (by simpa [qMin] using DEC_minFreeRows C A L0 h)
  have hr0 : r0 ≤ qMin C A L0 h := by simp [qMin]
  have hex : ∃ x, r0 ≤ x ∧ x ≤ n ∧ accept x = true :=
    ⟨qMin C A L0 h, hr0, hq, htrue⟩
  have hspec := boundedBinarySearch_spec accept r0 n hmono
  cases hres : (boundedBinarySearch accept r0 n).1 with
  | none =>
      exact False.elim ((hspec.1.mp hres) hex)
  | some m =>
      have hm := hspec.2.1 m hres
      have hmge : qMin C A L0 h ≤ m :=
        qMin_le C A L0 h hm.1 ((haccept m).mp hm.2.2.1)
      have hmle : m ≤ qMin C A L0 h := by
        by_contra hlt
        have hlt' : qMin C A L0 h < m := by omega
        have hfalse := hm.2.2.2 (qMin C A L0 h) hr0 hlt'
        rw [htrue] at hfalse
        exact Bool.noConfusion hfalse
      have hmq : m = qMin C A L0 h := le_antisymm hmle hmge
      simpa [hmq] using hres


open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion

/-- **Proposition 3(2) 的行提升.** 给定目标行 `Z`（每行落在 `W` 中，且与 `W₀` 一起张成 `W`），
存在恰有 `t` 行的 `R`，使 `R * M = Z` 且 `[L₀;R] * M` 的行空间恰为 `W`。
这就是"解 `t` 个相容线性系统"的矩阵形式：每个 `Z i ∈ rowSpace M` 给出一行 `u i`。 -/
theorem exists_lift_rows_of_basis {K : Type*} [Field K] {r0 n t : ℕ} {k : Type*}
    [Fintype k]
    (L0 : Matrix (Fin r0) (Fin n) K) (M : Matrix (Fin n) k K)
    (W : Submodule K (k → K)) (Z : Matrix (Fin t) k K)
    (hZ : ∀ i, Z i ∈ W) (hWT : W ≤ rowSpace M)
    (hspan : W = rowSpace (L0 * M) ⊔ Submodule.span K (Set.range Z)) :
    ∃ R : Matrix (Fin t) (Fin n) K, R * M = Z ∧
      rowSpace (Matrix.fromRows L0 R * M) = W := by
  classical
  have hZr : ∀ i, Z i ∈ rowSpace M := fun i => hWT (hZ i)
  choose u hu using fun i => (mem_rowSpace_iff_exists_vecMul M (Z i)).mp (hZr i)
  have hRM : Matrix.of u * M = Z := by
    ext i j
    have h := congrFun (hu i) j
    simpa [Matrix.of_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct] using h
  refine ⟨Matrix.of u, hRM, ?_⟩
  rw [Matrix.fromRows_mul, rowSpace_fromRows, hRM, hspan]
  rfl

end Q1.Section04_MinimalOrder.Subsection02_Optimization.Construction
