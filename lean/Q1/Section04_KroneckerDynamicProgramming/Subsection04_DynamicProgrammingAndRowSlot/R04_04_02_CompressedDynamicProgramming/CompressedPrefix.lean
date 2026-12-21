import Q1.Section04_KroneckerDynamicProgramming.Subsection04_DynamicProgrammingAndRowSlot.R04_04_01_BasicDynamicProgramming.Main

/-! 04.04.02：支配引理、压缩前沿、回溯与维数保持。由旧 06.02.03 的压缩部分迁入。 -/

namespace Q1.Section04_KroneckerDynamicProgramming.Subsection04_DynamicProgrammingAndRowSlot.CompressedDynamicProgramming

open Q1.Section04_KroneckerDynamicProgramming.Subsection04_DynamicProgrammingAndRowSlot.BasicDynamicProgramming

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
  | succ j ih =>
      rw [compressedFrontier, ih, nextStates_compress]
      rfl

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


/-- With the numerical test installed, compression retains all source dimensions. -/
theorem prefix_sourceDimensions (c g d : ℕ → ℕ) (size columns budget layer : ℕ)
    (start : PrefixState) :
    (compressedFrontier (prefixCheck c g d) columns budget start layer).image
      (fun s => size - (s.totalDegree + s.count)) =
    (frontier (prefixCheck c g d) columns budget start layer).image
      (fun s => size - (s.totalDegree + s.count)) :=
  image_compressedFrontier_eq (fun j total => size - (total + j))
    (prefixCheck c g d) columns budget start layer


end Q1.Section04_KroneckerDynamicProgramming.Subsection04_DynamicProgrammingAndRowSlot.CompressedDynamicProgramming
