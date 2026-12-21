import Mathlib

/-! 04.04.01：前缀状态、合法转移、基础动态规划与回溯接口。由旧 06.02.03 的基础部分迁入。 -/

namespace Q1.Section04_KroneckerDynamicProgramming.Subsection04_DynamicProgrammingAndRowSlot.BasicDynamicProgramming

structure PrefixState where
  count : ℕ
  lastDegree : ℕ
  totalDegree : ℕ
  deriving DecidableEq

def PrefixState.extend (s : PrefixState) (e : ℕ) : PrefixState :=
  ⟨s.count + 1, e, s.totalDegree + e⟩

theorem extension_weight (s : PrefixState) (e : ℕ) :
    (s.extend e).totalDegree + (s.extend e).count =
      s.totalDegree + s.count + (e + 1) := by simp [PrefixState.extend]; omega

/-- 后续每一步只依赖降序约束及新状态的列数、累计次数与末项。 -/
def LegalSuffix (test : ℕ → ℕ → ℕ → Prop) (s : PrefixState) : List ℕ → Prop
  | [] => True
  | e :: tail => e ≤ s.lastDegree ∧ test (s.count + 1) (s.totalDegree + e) e ∧
      LegalSuffix test (s.extend e) tail

/-- 在列数和累计次数相同时，较大的末项接纳较小末项的全部合法后缀。 -/
theorem legalSuffix_of_le_last (test : ℕ → ℕ → ℕ → Prop) {s t : PrefixState}
    (hc : s.count = t.count) (hd : s.totalDegree = t.totalDegree)
    (hl : s.lastDegree ≤ t.lastDegree) (tail : List ℕ) :
    LegalSuffix test s tail → LegalSuffix test t tail := by
  cases tail with
  | nil => exact id
  | cons e rest =>
    rintro ⟨he, ht, hr⟩
    have same : s.extend e = t.extend e := by simp [PrefixState.extend, hc, hd]
    exact ⟨he.trans hl, by simpa [hc, hd] using ht, same ▸ hr⟩


/-- 一步合法性：非增、列数未超、累计次数未超、前缀判据成立。 -/
def Allowed (test : ℕ → ℕ → ℕ → Prop) (maxCount budget : ℕ)
    (s : PrefixState) (e : ℕ) : Prop :=
  e ≤ s.lastDegree ∧ s.count < maxCount ∧ s.totalDegree + e ≤ budget ∧
    test (s.count + 1) (s.totalDegree + e) e

/-- 从状态 `s` 出发的完整可行延拓（DP 路径）。 -/
def Reachable (test : ℕ → ℕ → ℕ → Prop) (maxCount budget : ℕ)
    (s : PrefixState) : List ℕ → Prop
  | [] => True
  | e :: rest => Allowed test maxCount budget s e ∧
      Reachable test maxCount budget (s.extend e) rest

/-- **结论 69(d)（抽象支配引理）**：同一列数、同一累计次数下，末项较大的状态
接受末项较小状态的全部延拓。 -/
theorem reachable_of_le_last (test : ℕ → ℕ → ℕ → Prop) (maxCount budget : ℕ)
    {s t : PrefixState} (hc : s.count = t.count) (hd : s.totalDegree = t.totalDegree)
    (hl : s.lastDegree ≤ t.lastDegree) (l : List ℕ) :
    Reachable test maxCount budget s l → Reachable test maxCount budget t l := by
  induction l generalizing s t with
  | nil => intro _; trivial
  | cons e rest ih =>
    rintro ⟨ha, hr⟩
    have he : e ≤ t.lastDegree := ha.1.trans hl
    have hcount : t.count < maxCount := by simpa [hc] using ha.2.1
    have htotal : t.totalDegree + e ≤ budget := by simpa [hd] using ha.2.2.1
    have htest : test (t.count + 1) (t.totalDegree + e) e := by
      simpa [hc, hd] using ha.2.2.2
    have hsame : s.extend e = t.extend e := by simp [PrefixState.extend, hc, hd]
    exact ⟨⟨he, hcount, htotal, htest⟩, hsame ▸ hr⟩

/-- **结论 69(b)（同状态合并）**：到达同一状态的两条路径有相同的延拓集合。 -/
theorem reachable_congr (test : ℕ → ℕ → ℕ → Prop) (maxCount budget : ℕ)
    {s t : PrefixState} (h : s = t) (l : List ℕ) :
    Reachable test maxCount budget s l ↔ Reachable test maxCount budget t l := by
  rw [h]

/-- Enumerate exactly the permitted successors of the current frontier. -/
def nextStates (test : ℕ → ℕ → ℕ → Prop) [∀ j d e, Decidable (test j d e)] (maxCount budget : ℕ) (states : Finset PrefixState) :
    Finset PrefixState :=
  states.biUnion fun s =>
    ((Finset.range (budget + 1)).filter fun e =>
      e ≤ s.lastDegree ∧ s.count < maxCount ∧ s.totalDegree + e ≤ budget ∧
        test (s.count + 1) (s.totalDegree + e) e).image s.extend

theorem mem_nextStates (test : ℕ → ℕ → ℕ → Prop) [∀ j d e, Decidable (test j d e)] (maxCount budget : ℕ) (states : Finset PrefixState)
    (t : PrefixState) :
    t ∈ nextStates test maxCount budget states ↔
      ∃ s ∈ states, ∃ e, Allowed test maxCount budget s e ∧ s.extend e = t := by
  simp only [nextStates, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
    Finset.mem_range, Allowed]
  constructor
  · rintro ⟨s, hs, e, ⟨_, he⟩, rfl⟩
    exact ⟨s, hs, e, he, rfl⟩
  · rintro ⟨s, hs, e, he, rfl⟩
    exact ⟨s, hs, e, ⟨by have := he.2.2.1; omega, he⟩, rfl⟩


/-- Each layer keeps the real states in the full table, optionally compressed. -/
def frontier (test : ℕ → ℕ → ℕ → Prop) [∀ j d e, Decidable (test j d e)] (maxCount budget : ℕ) (start : PrefixState) : ℕ → Finset PrefixState
  | 0 => {start}
  | j + 1 => nextStates test maxCount budget (frontier test maxCount budget start j)


theorem reachable_append_singleton (test : ℕ → ℕ → ℕ → Prop) (maxCount budget : ℕ)
    (start : PrefixState) (path : List ℕ) (e : ℕ) :
    Reachable test maxCount budget start (path ++ [e]) ↔
      Reachable test maxCount budget start path ∧
        Allowed test maxCount budget (path.foldl PrefixState.extend start) e := by
  induction path generalizing start with
  | nil => simp [Reachable]
  | cons a path ih => simp [Reachable, ih, and_assoc]

/-- Every state in the full table is reached by a legal path of the given length, and conversely. -/
theorem mem_frontier (test : ℕ → ℕ → ℕ → Prop) [∀ j d e, Decidable (test j d e)]
    (maxCount budget : ℕ) (start t : PrefixState) (j : ℕ) :
    t ∈ frontier test maxCount budget start j ↔
      ∃ path : List ℕ, path.length = j ∧ Reachable test maxCount budget start path ∧
        path.foldl PrefixState.extend start = t := by
  induction j generalizing t with
  | zero => simp [frontier, Reachable, eq_comm]
  | succ j ih =>
    rw [frontier, mem_nextStates]
    constructor
    · rintro ⟨s, hs, e, he, rfl⟩
      obtain ⟨path, hlen, hpath, rfl⟩ := (ih s).mp hs
      exact ⟨path ++ [e], by simp [hlen],
        (reachable_append_singleton test maxCount budget start path e).mpr ⟨hpath, he⟩,
        by simp [List.foldl_append]⟩
    · rintro ⟨path, hlen, hpath, rfl⟩
      rcases List.eq_nil_or_concat path with hnil | ⟨initial, e, rfl⟩
      · simp [hnil] at hlen
      · simp only [List.concat_eq_append] at hpath hlen ⊢
        obtain ⟨hinit, he⟩ :=
          (reachable_append_singleton test maxCount budget start initial e).mp hpath
        exact ⟨initial.foldl PrefixState.extend start,
          (ih _).mpr ⟨initial, by simpa using hlen, hinit, rfl⟩, e, he,
          by simp [List.foldl_append]⟩


/-- Numerical part of the prefix test: Hall capacity and the tight-prefix determinant budget.
The DP supplies arguments in the order (count, total degree, new degree). -/
def prefixCheck (capacity genericRank detDegree : ℕ → ℕ) (j total e : ℕ) : Prop :=
  j ≤ capacity e ∧ (genericRank e = j → total = detDegree e)

instance (c g d : ℕ → ℕ) (j total e : ℕ) : Decidable (prefixCheck c g d j total e) := by
  unfold prefixCheck
  infer_instance


end Q1.Section04_KroneckerDynamicProgramming.Subsection04_DynamicProgrammingAndRowSlot.BasicDynamicProgramming
