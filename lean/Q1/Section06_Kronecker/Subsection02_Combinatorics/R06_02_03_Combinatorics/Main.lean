import Q1.Section06_Kronecker.Subsection02_Combinatorics.R06_02_03_Combinatorics.PinnedMaxLast
import Q1.Section06_Kronecker.Subsection02_Combinatorics.R06_02_03_Combinatorics.PinnedDP
import Q1.Section06_Kronecker.Subsection02_Combinatorics.R06_02_03_Combinatorics.QuotientRank
import Mathlib

/-! 前缀状态、合法后缀与最大末项压缩。 -/

namespace Q1.Section06_Kronecker.Subsection02_Combinatorics.DegreeCompression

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

/-- States are compared only within a fixed column count and total degree. -/
def Dominates (t s : PrefixState) : Prop :=
  t.count = s.count ∧ t.totalDegree = s.totalDegree ∧ s.lastDegree ≤ t.lastDegree
  deriving Decidable

/-- Retain those reachable representatives with no strictly larger last degree at their key. -/
def compress (states : Finset PrefixState) : Finset PrefixState :=
  states.filter fun s => ∀ t ∈ states, Dominates t s → t.lastDegree ≤ s.lastDegree

theorem compress_subset (states : Finset PrefixState) : compress states ⊆ states :=
  Finset.filter_subset _ _

theorem exists_dominant_compressed (states : Finset PrefixState) {s : PrefixState}
    (hs : s ∈ states) : ∃ t ∈ compress states, Dominates t s := by
  let candidates := states.filter fun t => Dominates t s
  have hs' : s ∈ candidates := Finset.mem_filter.mpr ⟨hs, rfl, rfl, le_rfl⟩
  let degrees := candidates.image PrefixState.lastDegree
  have hne : degrees.Nonempty := ⟨s.lastDegree, Finset.mem_image.mpr ⟨s, hs', rfl⟩⟩
  obtain ⟨t, ht, hdegree⟩ := Finset.mem_image.mp (Finset.max'_mem degrees hne)
  obtain ⟨hts, hdom⟩ := Finset.mem_filter.mp ht
  refine ⟨t, Finset.mem_filter.mpr ⟨hts, ?_⟩, hdom⟩
  intro u hu hut
  have hu' : u ∈ candidates := Finset.mem_filter.mpr
    ⟨hu, hut.1.trans hdom.1, hut.2.1.trans hdom.2.1, hdom.2.2.trans hut.2.2⟩
  rw [hdegree]
  exact Finset.le_max' degrees _ (Finset.mem_image.mpr ⟨u, hu', rfl⟩)

theorem dominates_extend {s t : PrefixState} (h : Dominates t s) (e : ℕ) :
    t.extend e = s.extend e := by
  simp [PrefixState.extend, h.1, h.2.1]

theorem allowed_of_dominates (test : ℕ → ℕ → ℕ → Prop) (maxCount budget : ℕ)
    {s t : PrefixState} {e : ℕ} (h : Dominates t s)
    (he : Allowed test maxCount budget s e) : Allowed test maxCount budget t e := by
  rw [Allowed, h.1, h.2.1]
  exact ⟨he.1.trans h.2.2, he.2⟩

/-- Every legal successor is unchanged by compressing the previous frontier. -/
theorem nextStates_compress (test : ℕ → ℕ → ℕ → Prop) [∀ j d e, Decidable (test j d e)] (maxCount budget : ℕ) (states : Finset PrefixState) :
    nextStates test maxCount budget (compress states) = nextStates test maxCount budget states := by
  ext t
  simp only [mem_nextStates]
  constructor
  · rintro ⟨s, hs, e, he, rfl⟩
    exact ⟨s, compress_subset states hs, e, he, rfl⟩
  · rintro ⟨s, hs, e, he, rfl⟩
    obtain ⟨u, hu, hdom⟩ := exists_dominant_compressed states hs
    exact ⟨u, hu, e, allowed_of_dominates test maxCount budget hdom he, dominates_extend hdom e⟩

/-- Each layer keeps the real states in the full table, optionally compressed. -/
def frontier (test : ℕ → ℕ → ℕ → Prop) [∀ j d e, Decidable (test j d e)] (maxCount budget : ℕ) (start : PrefixState) : ℕ → Finset PrefixState
  | 0 => {start}
  | j + 1 => nextStates test maxCount budget (frontier test maxCount budget start j)

def compressedFrontier (test : ℕ → ℕ → ℕ → Prop) [∀ j d e, Decidable (test j d e)] (maxCount budget : ℕ) (start : PrefixState) : ℕ → Finset PrefixState
  | 0 => compress {start}
  | j + 1 => compress (nextStates test maxCount budget
      (compressedFrontier test maxCount budget start j))

theorem compressedFrontier_eq (test : ℕ → ℕ → ℕ → Prop)
    [∀ j d e, Decidable (test j d e)]
    (maxCount budget : ℕ) (start : PrefixState) (j : ℕ) :
    compressedFrontier test maxCount budget start j =
      compress (frontier test maxCount budget start j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [compressedFrontier, ih, nextStates_compress, frontier]

theorem image_compress_eq {α : Type*} [DecidableEq α] (f : ℕ → ℕ → α)
    (states : Finset PrefixState) :
    (compress states).image (fun s => f s.count s.totalDegree) =
      states.image (fun s => f s.count s.totalDegree) := by
  ext x
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, compress_subset states hs, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨t, ht, hdom⟩ := exists_dominant_compressed states hs
    exact ⟨t, ht, by rw [hdom.1, hdom.2.1]⟩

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


section Traceback

variable (test : ℕ → ℕ → ℕ → Prop) [∀ j d e, Decidable (test j d e)]
variable (maxCount budget : ℕ)

private def predecessor (states : Finset PrefixState) (t : PrefixState)
    (ht : t ∈ nextStates test maxCount budget states) :
    { s : PrefixState // s ∈ states ∧ Allowed test maxCount budget s t.lastDegree ∧
      s.extend t.lastDegree = t } := by
  letI (s : PrefixState) : Decidable (Allowed test maxCount budget s t.lastDegree) := by
    unfold Allowed
    infer_instance
  let candidates := states.filter fun s =>
    Allowed test maxCount budget s t.lastDegree ∧ s.extend t.lastDegree = t
  let degrees := candidates.image PrefixState.lastDegree
  have hn : degrees.Nonempty := by
    obtain ⟨s, hs, e, ha, he⟩ := (mem_nextStates _ _ _ _ _).mp ht
    have hl : t.lastDegree = e := he ▸ rfl
    exact ⟨s.lastDegree, Finset.mem_image.mpr
      ⟨s, Finset.mem_filter.mpr ⟨hs, hl.symm ▸ ha, hl.symm ▸ he⟩, rfl⟩⟩
  let m := degrees.min' hn
  let recover := fun (v : PrefixState) (last : ℕ) =>
    (⟨v.count - 1, last, v.totalDegree - v.lastDegree⟩ : PrefixState)
  refine ⟨recover t m, ?_⟩
  obtain ⟨s, hs, hm⟩ := Finset.mem_image.mp (Finset.min'_mem degrees hn)
  obtain ⟨hs, ha, he⟩ := Finset.mem_filter.mp hs
  have undo (u : PrefixState) (e : ℕ) : recover (u.extend e) u.lastDegree = u := by
    cases u
    simp [recover, PrefixState.extend]
  have eq : recover t m = s := by
    change recover t (degrees.min' hn) = s
    rw [← hm]
    exact (congrArg (fun v => recover v s.lastDegree) he).symm.trans (undo s _)
  rw [eq]
  exact ⟨hs, ha, he⟩

/-- Recover one legal degree list for a retained endpoint, recomputing previous layers. -/
def traceback (start : PrefixState) : (j : ℕ) → (t : PrefixState) →
    t ∈ compressedFrontier test maxCount budget start j →
    { path : List ℕ // path.length = j ∧ Reachable test maxCount budget start path ∧
      path.foldl PrefixState.extend start = t }
  | 0, t, ht => by
    have he : t = start := Finset.mem_singleton.mp (compress_subset _ ht)
    exact ⟨[], rfl, trivial, he.symm⟩
  | j + 1, t, ht => by
    let s := predecessor test maxCount budget _ t (compress_subset _ ht)
    let path := traceback start j s.val s.property.1
    obtain ⟨hlen, hr, hend⟩ := path.property
    refine ⟨path.val ++ [t.lastDegree], by simp [hlen], ?_, ?_⟩
    · apply (reachable_append_singleton _ _ _ _ _ _).mpr
      exact ⟨hr, by rw [hend]; exact s.property.2.1⟩
    · simpa [List.foldl_append, hend] using s.property.2.2

end Traceback
/-- All dimensions are preserved, by applying the theorem to any function of count and degree. -/
theorem image_compressedFrontier_eq {α : Type*} [DecidableEq α] (f : ℕ → ℕ → α)
    (test : ℕ → ℕ → ℕ → Prop) [∀ j d e, Decidable (test j d e)]
    (maxCount budget : ℕ) (start : PrefixState) (j : ℕ) :
    (compressedFrontier test maxCount budget start j).image (fun s => f s.count s.totalDegree) =
      (frontier test maxCount budget start j).image (fun s => f s.count s.totalDegree) := by
  rw [compressedFrontier_eq, image_compress_eq]

/-- Numerical part of the prefix test: Hall capacity and the tight-prefix determinant budget.
The DP supplies arguments in the order (count, total degree, new degree). -/
def prefixCheck (capacity genericRank detDegree : ℕ → ℕ) (j total e : ℕ) : Prop :=
  j ≤ capacity e ∧ (genericRank e = j → total = detDegree e)

instance (c g d : ℕ → ℕ) (j total e : ℕ) : Decidable (prefixCheck c g d j total e) := by
  unfold prefixCheck
  infer_instance

/-- With the numerical test installed, compression retains all source dimensions. -/
theorem prefix_sourceDimensions (c g d : ℕ → ℕ) (size columns budget layer : ℕ)
    (start : PrefixState) :
    (compressedFrontier (prefixCheck c g d) columns budget start layer).image
      (fun s => size - (s.totalDegree + s.count)) =
    (frontier (prefixCheck c g d) columns budget start layer).image
      (fun s => size - (s.totalDegree + s.count)) :=
  image_compressedFrontier_eq (fun j total => size - (total + j))
    (prefixCheck c g d) columns budget start layer


end Q1.Section06_Kronecker.Subsection02_Combinatorics.DegreeCompression

