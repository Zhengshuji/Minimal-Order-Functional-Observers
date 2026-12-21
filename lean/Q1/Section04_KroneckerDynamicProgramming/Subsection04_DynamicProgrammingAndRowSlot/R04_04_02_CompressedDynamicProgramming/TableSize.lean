import Q1.Section04_KroneckerDynamicProgramming.Subsection04_DynamicProgrammingAndRowSlot.R04_04_02_CompressedDynamicProgramming.PinnedMaxLast

/-!
# Size of the compressed table

The compressed table keeps one entry for each pair `(count, total)`.  At layer
`j`, the count is `j` and the total lies in `range (degreeBudget + 1)`, giving
at most `degreeBudget + 1` entries per layer and
`(maxCount + 1) * (degreeBudget + 1)` entries over all layers.
-/

namespace Q1.Section04_KroneckerDynamicProgramming.Subsection04_DynamicProgrammingAndRowSlot.CompressedDynamicProgramming.PinnedMaxLast

open Q1.Section04_KroneckerDynamicProgramming.Subsection04_DynamicProgrammingAndRowSlot.BasicDynamicProgramming.PinnedDP

/-- The key retained by the compression: the table column and the total
degree. -/
def entryKey (e : Entry) : ℕ × ℕ := (e.state.count, e.state.total)

theorem nodup_keys_insert (e : Entry) :
    ∀ {rows : List Entry}, (rows.map entryKey).Nodup →
      ((insert e rows).map entryKey).Nodup := by
  intro rows
  induction rows with
  | nil =>
      intro _
      simp [insert, entryKey]
  | cons r rs ih =>
      intro h
      rw [List.map_cons] at h
      rcases List.nodup_cons.mp h with ⟨hnot, hnod⟩
      by_cases hkey : entryKey r = entryKey e
      · have hk : r.state.count = e.state.count ∧ r.state.total = e.state.total := by
          simpa [entryKey, Prod.ext_iff] using hkey
        have he_not : entryKey e ∉ rs.map entryKey := by
          rw [← hkey]
          exact hnot
        by_cases hle : r.state.last ≤ e.state.last
        · have hres : ((insert e (r :: rs)).map entryKey) =
              entryKey e :: rs.map entryKey := by
            simp [insert, hk, hle]
          rw [hres]
          exact List.nodup_cons.mpr ⟨he_not, hnod⟩
        · have hres : ((insert e (r :: rs)).map entryKey) =
              entryKey r :: rs.map entryKey := by
            simp [insert, hk, hle]
          rw [hres]
          exact List.nodup_cons.mpr ⟨hnot, hnod⟩
      · have hknot :
            ¬ (r.state.count = e.state.count ∧ r.state.total = e.state.total) := by
          intro hc
          exact hkey (by simpa [entryKey] using hc)
        have hr_not : entryKey r ∉ (insert e rs).map entryKey := by
          intro hmem
          rcases List.mem_map.mp hmem with ⟨y, hy, hyk⟩
          have hy' : y ∈ e :: rs := mem_insert_subset hy
          rcases List.mem_cons.mp hy' with rfl | hyrs
          · exact hkey hyk.symm
          · exact hnot (List.mem_map.mpr ⟨y, hyrs, hyk⟩)
        have hres : ((insert e (r :: rs)).map entryKey) =
            entryKey r :: (insert e rs).map entryKey := by
          simp [insert, hknot]
        rw [hres]
        exact List.nodup_cons.mpr ⟨hr_not, ih hnod⟩

theorem nodup_keys_compress (rows : List Entry) :
    ((compress rows).map entryKey).Nodup := by
  unfold compress
  induction rows with
  | nil => simp
  | cons r rs ih =>
      simp only [List.foldr_cons]
      exact nodup_keys_insert r ih

theorem nodup_keys_tableMax (cfg : Config) (j : ℕ) :
    ((tableMax cfg j).map entryKey).Nodup := by
  cases j with
  | zero => simp [tableMax, initial, entryKey]
  | succ j =>
      simp only [tableMax]
      exact nodup_keys_compress (candidates cfg (tableMax cfg j))

theorem mem_tableMax_state {cfg : Config} {j : ℕ} {e : Entry}
    (he : e ∈ tableMax cfg j) :
    e.state.count = j ∧ e.state.total ≤ cfg.degreeBudget := by
  have hv := tableMax_sound he
  exact ⟨hv.tally.1, hv.bounded.2⟩

/-- A single compressed layer has at most `degreeBudget + 1` entries. -/
theorem tableMax_length_le (cfg : Config) (j : ℕ) :
    (tableMax cfg j).length ≤ cfg.degreeBudget + 1 := by
  let l := tableMax cfg j
  have hkey := nodup_keys_tableMax cfg j
  have hstate : ∀ e ∈ l, e.state.count = j ∧ e.state.total ≤ cfg.degreeBudget :=
    fun e he => mem_tableMax_state he
  have hnod : l.Nodup := List.Nodup.of_map entryKey hkey
  have htot : (l.map (fun e => e.state.total)).Nodup := by
    apply List.Nodup.map_on (f := fun e => e.state.total) (l := l) ?_ hnod
    intro x hx y hy hxy
    apply List.inj_on_of_nodup_map hkey
    · exact hx
    · exact hy
    · simp [entryKey, (hstate x hx).1, (hstate y hy).1, hxy]
  have hsub : (l.map (fun e => e.state.total)).toFinset ⊆
      Finset.range (cfg.degreeBudget + 1) := by
    intro t ht
    rw [List.mem_toFinset] at ht
    rcases List.mem_map.mp ht with ⟨e, he, rfl⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hstate e he).2)
  have hcard : (l.map (fun e => e.state.total)).toFinset.card ≤
      cfg.degreeBudget + 1 := by
    simpa using Finset.card_le_card hsub
  have hlen : l.length = (l.map (fun e => e.state.total)).toFinset.card := by
    rw [List.toFinset_card_of_nodup htot]
    simp
  change l.length ≤ cfg.degreeBudget + 1
  omega

/-- Bound for the flattened list of table layers below `n`. -/
theorem flatMap_range_tableMax_length_le (cfg : Config) (n : ℕ) :
    ((List.range n).flatMap (fun j => tableMax cfg j)).length ≤
      n * (cfg.degreeBudget + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ]
      simp only [List.flatMap_append, List.flatMap_singleton, List.length_append,
        List.length_singleton]
      calc
        ((List.range n).flatMap (fun j => tableMax cfg j)).length +
            (tableMax cfg n).length
            ≤ n * (cfg.degreeBudget + 1) + (cfg.degreeBudget + 1) :=
              Nat.add_le_add ih (tableMax_length_le cfg n)
        _ = (n + 1) * (cfg.degreeBudget + 1) := by ring

/-- All layers together have at most `(maxCount + 1) (degreeBudget + 1)`
entries. -/
theorem tableMax_total_length_le (cfg : Config) :
    ((List.range (cfg.maxCount + 1)).flatMap (fun j => tableMax cfg j)).length ≤
      (cfg.maxCount + 1) * (cfg.degreeBudget + 1) :=
  flatMap_range_tableMax_length_le cfg (cfg.maxCount + 1)

end Q1.Section04_KroneckerDynamicProgramming.Subsection04_DynamicProgrammingAndRowSlot.CompressedDynamicProgramming.PinnedMaxLast
