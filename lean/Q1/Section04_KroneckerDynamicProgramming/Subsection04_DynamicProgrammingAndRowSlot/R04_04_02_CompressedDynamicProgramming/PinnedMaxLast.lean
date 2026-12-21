import Q1.Section04_KroneckerDynamicProgramming.Subsection04_DynamicProgrammingAndRowSlot.R04_04_01_BasicDynamicProgramming.Main

/-!
# Maximum-last-degree compression for the splitting-type DP

For each pair `(count, total)` the table keeps one entry with the largest `last`.
Larger last degrees dominate smaller ones: every continuation allowed from the
smaller entry is allowed from the larger one, and the resulting state depends
only on the new degree.  Hence the compressed table retains every attainable
source dimension.
-/

namespace Q1.Section04_KroneckerDynamicProgramming.Subsection04_DynamicProgrammingAndRowSlot.CompressedDynamicProgramming.PinnedMaxLast

open Q1.Section04_KroneckerDynamicProgramming.Subsection04_DynamicProgrammingAndRowSlot.BasicDynamicProgramming.PinnedDP

/-- Insert an entry, keeping one entry per `(count, total)` pair with the
largest `last`. -/
def insert (e : Entry) : List Entry → List Entry
  | [] => [e]
  | r :: rs =>
      if r.state.count = e.state.count ∧ r.state.total = e.state.total then
        (if r.state.last ≤ e.state.last then e else r) :: rs
      else r :: insert e rs

/-- Compress a list of entries by `insert`. -/
def compress (rows : List Entry) : List Entry := rows.foldr insert []

/-- The compressed table: row `j` keeps one entry per `(count, total)` with the
largest `last`. -/
def tableMax (cfg : Config) : ℕ → List Entry
  | 0 => [initial cfg]
  | j + 1 => compress (candidates cfg (tableMax cfg j))

/-- A larger last degree allows every continuation allowed from a smaller one. -/
theorem allowed_mono {cfg : Config} {s₁ s₂ : State}
    (hc : s₁.count = s₂.count) (ht : s₁.total = s₂.total) (hl : s₁.last ≤ s₂.last)
    {f : ℕ} (h : Allowed cfg s₁ f) : Allowed cfg s₂ f := by
  rcases h with ⟨hf, hcount, hbudget, hprefix⟩
  refine ⟨le_trans hf hl, ?_, ?_, ?_⟩
  · simpa [hc] using hcount
  · simpa [ht] using hbudget
  · simpa [hc, ht] using hprefix

theorem mem_insert_subset {e x : Entry} {rows : List Entry}
    (h : e ∈ insert x rows) : e ∈ x :: rows := by
  induction rows with
  | nil => simpa [insert] using h
  | cons r rs ih =>
      by_cases hkey : r.state.count = x.state.count ∧ r.state.total = x.state.total
      · by_cases hle : r.state.last ≤ x.state.last
        · simp only [insert, hkey, if_true, hle] at h
          rcases List.mem_cons.mp h with hEq | hmem
          · rw [hEq]; simp [insert, hkey, hle]
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem)
        · simp only [insert, hkey, if_true, hle, if_false] at h
          rcases List.mem_cons.mp h with hEq | hmem
          · rw [hEq]; simp [insert, hkey, hle]
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem)
      · simp only [insert, hkey, if_false] at h
        rcases List.mem_cons.mp h with hEq | hmem
        · rw [hEq]; simp [insert, hkey]
        · have hx := ih hmem
          rcases List.mem_cons.mp hx with hEq2 | hmem'
          · rw [hEq2]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem')

theorem mem_compress {e : Entry} {rows : List Entry} (h : e ∈ compress rows) : e ∈ rows := by
  induction rows with
  | nil => simpa [compress] using h
  | cons r rs ih =>
      have h' : e ∈ insert r (compress rs) := by simpa [compress] using h
      have hx : e ∈ r :: compress rs := mem_insert_subset h'
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hmem)

/-- The inserted entry is represented in the result with its key and at least
its last degree. -/
theorem insert_self (x : Entry) (rows : List Entry) :
    ∃ e ∈ insert x rows, e.state.count = x.state.count ∧
      e.state.total = x.state.total ∧ x.state.last ≤ e.state.last := by
  induction rows with
  | nil => exact ⟨x, by simp [insert], rfl, rfl, le_rfl⟩
  | cons head tail ih =>
      by_cases hkey : head.state.count = x.state.count ∧ head.state.total = x.state.total
      · by_cases hle : head.state.last ≤ x.state.last
        · refine ⟨x, ?_, rfl, rfl, le_rfl⟩
          simp [insert, hkey, hle]
        · refine ⟨head, ?_, hkey.1, hkey.2, le_of_not_ge hle⟩
          simp [insert, hkey, hle]
      · obtain ⟨e, he, hc, ht, hl⟩ := ih
        refine ⟨e, ?_, hc, ht, hl⟩
        simp [insert, hkey, he]

/-- Every entry of the original list has a representative in the compressed
list with the same key and at least its last degree. -/
theorem insert_complete {x : Entry} {r : Entry} {rows : List Entry} (hr : r ∈ rows) :
    ∃ e ∈ insert x rows, e.state.count = r.state.count ∧
      e.state.total = r.state.total ∧ r.state.last ≤ e.state.last := by
  induction rows with
  | nil => simp at hr
  | cons head tail ih =>
      by_cases hkey : head.state.count = x.state.count ∧ head.state.total = x.state.total
      · rcases List.mem_cons.mp hr with hEq | hmem
        · rw [hEq]
          by_cases hle : head.state.last ≤ x.state.last
          · refine ⟨x, ?_, hkey.1.symm, hkey.2.symm, hle⟩
            simp [insert, hkey, hle]
          · refine ⟨head, ?_, rfl, rfl, le_rfl⟩
            simp [insert, hkey, hle]
        · obtain ⟨e, he, hc, ht, hl⟩ := ih hmem
          by_cases hex : e = x
          · rw [hex] at hc ht hl
            by_cases hle : head.state.last ≤ x.state.last
            · refine ⟨x, ?_, hc, ht, hl⟩
              simp [insert, hkey, hle]
            · refine ⟨head, ?_, hkey.1.trans hc, hkey.2.trans ht,
                le_trans hl (le_of_not_ge hle)⟩
              simp [insert, hkey, hle]
          · have he' : e ∈ tail := by
              have hx := mem_insert_subset he
              rcases List.mem_cons.mp hx with h | h
              · exact absurd h hex
              · exact h
            refine ⟨e, ?_, hc, ht, hl⟩
            simp only [insert, hkey, if_true]
            exact List.mem_cons_of_mem _ he'
      · rcases List.mem_cons.mp hr with hEq | hmem
        · rw [hEq]
          refine ⟨head, ?_, rfl, rfl, le_rfl⟩
          simp [insert, hkey]
        · obtain ⟨e, he, hc, ht, hl⟩ := ih hmem
          refine ⟨e, ?_, hc, ht, hl⟩
          simp only [insert, hkey, if_false]
          exact List.mem_cons_of_mem _ he

theorem compress_complete {r : Entry} {rows : List Entry} (hr : r ∈ rows) :
    ∃ e ∈ compress rows, e.state.count = r.state.count ∧
      e.state.total = r.state.total ∧ r.state.last ≤ e.state.last := by
  induction rows with
  | nil => simp at hr
  | cons head tail ih =>
      rcases List.mem_cons.mp hr with hEq | hmem
      · rw [hEq]
        exact insert_self head (compress tail)
      · obtain ⟨e, he, hc, ht, hl⟩ := ih hmem
        obtain ⟨e', he', hc', ht', hl'⟩ :=
          insert_complete (x := head) (rows := compress tail) he
        exact ⟨e', he', hc'.trans hc, ht'.trans ht, le_trans hl hl'⟩

theorem tableMax_sound {cfg : Config} {j : ℕ} {e : Entry}
    (h : e ∈ tableMax cfg j) : Valid cfg j e := by
  induction j generalizing e with
  | zero =>
      have he : e = initial cfg := by simpa [tableMax] using h
      subst he
      exact Valid.start
  | succ j ih =>
      have h' : e ∈ compress (candidates cfg (tableMax cfg j)) := h
      obtain ⟨old, hold, f, ⟨hf, ha⟩, rfl⟩ :=
        (mem_candidates (cfg := cfg) (rows := tableMax cfg j)).mp
          (mem_compress h')
      exact Valid.step (ih hold) hf ha

theorem tableMax_complete {cfg : Config} {j : ℕ} {e : Entry} (h : Valid cfg j e) :
    ∃ e' ∈ tableMax cfg j, e'.state.count = e.state.count ∧
      e'.state.total = e.state.total ∧ e.state.last ≤ e'.state.last := by
  induction h with
  | start =>
      exact ⟨initial cfg, by simp [tableMax], rfl, rfl, le_rfl⟩
  | @step j e f _ hf ha ih =>
      obtain ⟨e', he', hc, ht, hl⟩ := ih
      have ha' : Allowed cfg e'.state f := allowed_mono hc.symm ht.symm hl ha
      have hmem : extend e' f ∈ candidates cfg (tableMax cfg j) :=
        mem_candidates.mpr ⟨e', he', f, ⟨hf, ha'⟩, rfl⟩
      obtain ⟨e'', he'', hc'', ht'', hl''⟩ := compress_complete hmem
      have hlast : f ≤ e''.state.last := by
        have : (extend e' f).state.last = f := rfl
        exact this ▸ hl''
      refine ⟨e'', he'', ?_, ?_, ?_⟩
      · show e''.state.count = (extend e f).state.count
        simp [extend, advance] at hc'' ⊢
        omega
      · show e''.state.total = (extend e f).state.total
        simp [extend, advance] at ht'' ⊢
        omega
      · show (extend e f).state.last ≤ e''.state.last
        exact hlast

theorem tableMax_dimension_iff {cfg : Config} {j sourceSize w : ℕ} :
    w ∈ (tableMax cfg j).map (fun e => sourceDim sourceSize e.state) ↔
      ∃ e, Valid cfg j e ∧ sourceDim sourceSize e.state = w := by
  constructor
  · intro h
    obtain ⟨e, he, hw⟩ := List.mem_map.mp h
    exact ⟨e, tableMax_sound he, hw⟩
  · rintro ⟨e, he, rfl⟩
    obtain ⟨e', he', hc, ht, hl⟩ := tableMax_complete he
    refine List.mem_map.mpr ⟨e', he', ?_⟩
    simp [sourceDim, hc, ht]

/-- Compression preserves the complete dimension specification, including
a genuine degree list that witnesses each retained dimension. -/
theorem tableMax_readback_dimension_iff {cfg : Config} {j sourceSize w : ℕ} :
    w ∈ (tableMax cfg j).map (fun entry => sourceDim sourceSize entry.state) ↔
      ∃ degrees : List ℕ, degrees.length = j ∧ ReadbackOK cfg degrees ∧
        sourceSize - (degrees.sum + degrees.length) = w :=
  tableMax_dimension_iff.trans (table_dimension_iff.symm.trans table_readback_dimension_iff)

/-- Range over every possible number of columns, not just the final layer. -/
def allDimensions (cfg : Config) (sourceSize : ℕ) : Finset ℕ :=
  ((List.range (cfg.maxCount + 1)).flatMap
    (fun j => (tableMax cfg j).map (fun e => sourceDim sourceSize e.state))).toFinset

theorem mem_allDimensions_iff (cfg : Config) (sourceSize w : ℕ) :
    w ∈ allDimensions cfg sourceSize ↔ ∃ degrees : List ℕ,
      degrees.length ≤ cfg.maxCount ∧ ReadbackOK cfg degrees ∧
      sourceSize - (degrees.sum + degrees.length) = w := by
  simp only [allDimensions, List.mem_toFinset, List.mem_flatMap, List.mem_range,
    tableMax_readback_dimension_iff, Nat.lt_succ_iff]
  constructor
  · rintro ⟨j, hj, degrees, rfl, hvalid, hw⟩
    exact ⟨degrees, hj, hvalid, hw⟩
  · rintro ⟨degrees, hj, hvalid, hw⟩
    exact ⟨degrees.length, hj, degrees, rfl, hvalid, hw⟩

end Q1.Section04_KroneckerDynamicProgramming.Subsection04_DynamicProgrammingAndRowSlot.CompressedDynamicProgramming.PinnedMaxLast

