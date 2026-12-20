import Mathlib
open scoped BigOperators

namespace Q1.Section04_KroneckerDynamicProgramming.Subsection01_KroneckerDecomposition.KroneckerDecomposition.PinnedChains

def chainRank (ν : List ℕ) (i : ℕ) : ℕ := (ν.map (fun l => min i l)).sum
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

/-- 过滤按「等于 k」与「至少 k+1」拆分后的长度加法。 -/
lemma filter_length_split (ν : List ℕ) (k : ℕ) :
    (ν.filter (fun l => k ≤ l)).length =
      (ν.filter (fun l => l = k)).length + (ν.filter (fun l => k + 1 ≤ l)).length := by
  induction ν with
  | nil => simp
  | cons a t ih =>
      have key : (if k ≤ a then 1 else 0) =
          (if a = k then 1 else 0) + (if k + 1 ≤ a then 1 else 0) := by
        by_cases h : k ≤ a
        · by_cases hk : a = k
          · subst hk; simp
          · have h2 : k + 1 ≤ a := by omega
            simp [h, hk, h2]
        · have h1 : a ≠ k := by omega
          have h2 : ¬ k + 1 ≤ a := by omega
          simp [h, h1, h2]
      simp only [List.filter_cons]
      split <;> split <;> split <;> simp_all <;> omega

/-- 块计数：链长恰为 `a+2` 的条数。 -/
def blockCount (ν : List ℕ) (a : ℕ) : ℕ := (ν.filter (fun l => l = a + 2)).length

/-- **块重数公式**：`m_a = d_{a+2} - d_{a+3}`。 -/
theorem blockCount_eq_increment_diff (ν : List ℕ) (a : ℕ) :
    blockCount ν a = chainIncrement ν (a + 2) - chainIncrement ν (a + 3) := by
  rw [chainIncrement_eq_count ν (by omega : 1 ≤ a + 2),
    chainIncrement_eq_count ν (by omega : 1 ≤ a + 3)]
  have hsplit := filter_length_split ν (a + 2)
  have hk : a + 2 + 1 = a + 3 := by omega
  rw [hk] at hsplit
  unfold blockCount
  omega

/-- **共轭分拆恒等式**：秩增量 `d` 的链长（`ν_i = #{j | i < d_j}`）满足
`Σ_{i=0}^{K} min(K, ν_i) = Σ_{j<K} d_j`（在 `d_j ≤ K+1` 下）。 -/
theorem sum_min_filter_card (d : ℕ → ℕ) (K : ℕ) (hd : ∀ j < K, d j ≤ K + 1) :
    (∑ i ∈ Finset.range (K + 1),
        min K ((Finset.range K).filter (fun j => i < d j)).card)
      = ∑ j ∈ Finset.range K, d j := by
  have h1 : ∀ i ∈ Finset.range (K + 1),
      min K ((Finset.range K).filter (fun j => i < d j)).card
        = ∑ j ∈ Finset.range K, if i < d j then 1 else 0 := by
    intro i _
    have hcard : ((Finset.range K).filter (fun j => i < d j)).card ≤ K := by
      simpa using Finset.card_filter_le (Finset.range K) (fun j => i < d j)
    rw [min_eq_right hcard, Finset.card_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hdj : d j ≤ K + 1 := hd j (Finset.mem_range.mp hj)
  rw [← Finset.card_filter]
  have hfilter : (Finset.range (K + 1)).filter (fun i => i < d j) = Finset.range (d j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilter, Finset.card_range]

/-- 链侧块计数的重标号：`ν_i = a_i + 2`。 -/
lemma blockCount_map_add_two (a : List ℕ) (k : ℕ) :
    ((a.map (fun x => x + 2)).filter (fun l => l = k + 2)).length
      = (a.filter (fun x => x = k)).length := by
  induction a with
  | nil => simp
  | cons x t ih =>
      simp only [List.map_cons, List.filter_cons, List.length_cons]
      by_cases h : x = k
      · have h2 : x + 2 = k + 2 := by omega
        simp [h, h2, ih]
      · have h2 : x + 2 ≠ k + 2 := by omega
        simp [h, h2, ih]

end Q1.Section04_KroneckerDynamicProgramming.Subsection01_KroneckerDecomposition.KroneckerDecomposition.PinnedChains
