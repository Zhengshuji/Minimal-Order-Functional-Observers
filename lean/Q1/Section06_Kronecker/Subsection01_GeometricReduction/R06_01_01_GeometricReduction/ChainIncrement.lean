import Mathlib

namespace Q1.Section06_Kronecker.Subsection01_GeometricReduction.PinnedChains

/-- 链秩：`ν` 的前 `i` 层截断长度之和。 -/
def chainRank (ν : List ℕ) (i : ℕ) : ℕ := (ν.map (fun l => min i l)).sum

/-- 链增量：第 `i` 层比第 `i-1` 层多出的秩。 -/
def chainIncrement (ν : List ℕ) (i : ℕ) : ℕ := chainRank ν i - chainRank ν (i - 1)

lemma chainRank_cons (a : ℕ) (t : List ℕ) (i : ℕ) :
    chainRank (a :: t) i = min i a + chainRank t i := by
  simp [chainRank]

lemma chainRank_mono (ν : List ℕ) {i j : ℕ} (h : i ≤ j) : chainRank ν i ≤ chainRank ν j := by
  induction ν with
  | nil => simp [chainRank]
  | cons a t ih =>
      rw [chainRank_cons, chainRank_cons]
      exact Nat.add_le_add (min_le_min h le_rfl) ih

lemma min_sub_pred (a i : ℕ) (hi : 1 ≤ i) :
    min i a - min (i - 1) a = if i ≤ a then 1 else 0 := by
  by_cases hia : i ≤ a
  · rw [if_pos hia]
    have h1 : min i a = i := Nat.min_eq_left hia
    have h2 : min (i - 1) a = i - 1 :=
      Nat.min_eq_left (le_trans (Nat.sub_le i 1) hia)
    omega
  · rw [if_neg hia]
    have hai : a < i := lt_of_not_ge hia
    have h1 : min i a = a := Nat.min_eq_right (le_of_lt hai)
    have h2 : min (i - 1) a = a := Nat.min_eq_right (Nat.le_sub_one_of_lt hai)
    omega

/-- **正指标处的链增量等于过滤计数**：`chainIncrement ν i = #{l ∈ ν | i ≤ l}`（`1 ≤ i`）。 -/
theorem chainIncrement_eq_count (ν : List ℕ) {i : ℕ} (hi : 1 ≤ i) :
    chainIncrement ν i = (ν.filter (fun l => i ≤ l)).length := by
  induction ν with
  | nil => simp [chainIncrement, chainRank]
  | cons a t ih =>
      have hR := chainRank_mono t (Nat.sub_le i 1)
      have hm : min (i - 1) a ≤ min i a := min_le_min (Nat.sub_le i 1) le_rfl
      rw [chainIncrement, chainRank_cons, chainRank_cons]
      have hsub : (min i a + chainRank t i) - (min (i - 1) a + chainRank t (i - 1))
          = (min i a - min (i - 1) a) + (chainRank t i - chainRank t (i - 1)) := by
        omega
      rw [hsub, min_sub_pred a i hi]
      change (if i ≤ a then 1 else 0) + chainIncrement t i = _
      rw [ih]
      by_cases hia : i ≤ a
      · rw [if_pos hia]
        simp [hia]
        omega
      · rw [if_neg hia]
        simp [hia]

end Q1.Section06_Kronecker.Subsection01_GeometricReduction.PinnedChains
