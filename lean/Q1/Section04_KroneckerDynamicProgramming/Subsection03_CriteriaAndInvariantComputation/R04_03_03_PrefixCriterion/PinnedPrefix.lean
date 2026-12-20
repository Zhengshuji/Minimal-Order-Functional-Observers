import Mathlib


/-!
# Pointwise Hall = prefix conditions for a decreasing flag

The DP of `PINNED_SPLITTING_DP.md` reduces the pointwise Hall condition of a
fixed splitting type to prefix conditions `c(e_j) ≥ j`.  This file proves the
underlying combinatorial lemma at a single frequency: for a family of allowed
spaces `V e` that decreases with `e` (a column of degree `e` times a linear
form lands in degree `e-1`), Hall for all label subsets is equivalent to

  `finrank (V e) ≥ #{e' ∈ L : e' ≥ e}`   for every label `e ∈ L`.

The paper writes this as `c(e_j) ≥ j` after sorting the labels decreasingly.
-/

namespace Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.PrefixCriterion

open Module

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- For a decreasing family of subspaces, the sum over `J` is the space at the
minimal label. -/
theorem sup_eq_min {V : ℕ → Submodule K W} (hmono : ∀ a b, a ≤ b → V b ≤ V a)
    (J : Finset ℕ) (hne : J.Nonempty) :
    Finset.sup J V = V (J.min' hne) := by
  apply le_antisymm
  · refine Finset.sup_le ?_
    intro j hj
    exact hmono (J.min' hne) j (Finset.min'_le J j hj)
  · exact Finset.le_sup (s := J) (f := V) (Finset.min'_mem J hne)

/-- Pointwise Hall for a decreasing family of allowed spaces is equivalent to
the prefix conditions `finrank (V e) ≥ #{e' ∈ L : e' ≥ e}`. -/
theorem hall_iff_prefix (L : Finset ℕ) {V : ℕ → Submodule K W}
    (hmono : ∀ a b, a ≤ b → V b ≤ V a) :
    (∀ J : Finset ℕ, J ⊆ L → J.Nonempty →
      J.card ≤ finrank K (Finset.sup J V : Submodule K W)) ↔
      (∀ e ∈ L, (L.filter (fun a => e ≤ a)).card ≤ finrank K (V e)) := by
  constructor
  · intro hhall e he
    let P : Finset ℕ := L.filter (fun a => e ≤ a)
    have hPne : P.Nonempty := ⟨e, Finset.mem_filter.mpr ⟨he, le_rfl⟩⟩
    have hPL : P ⊆ L := Finset.filter_subset _ _
    have hcard := hhall P hPL hPne
    have hsup : Finset.sup P V = V e := by
      rw [sup_eq_min hmono P hPne]
      congr 1
      apply le_antisymm
      · exact Finset.min'_le P e (Finset.mem_filter.mpr ⟨he, le_rfl⟩)
      · apply Finset.le_min' P hPne
        intro a ha
        exact (Finset.mem_filter.mp ha).2
    rwa [hsup] at hcard
  · intro hpref J hJL hJne
    let m := J.min' hJne
    have hmJ : m ∈ J := Finset.min'_mem J hJne
    have hmL : m ∈ L := hJL hmJ
    have hsub : J ⊆ L.filter (fun a => m ≤ a) := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨hJL hj, Finset.min'_le J j hj⟩
    have hcard : J.card ≤ (L.filter (fun a => m ≤ a)).card :=
      Finset.card_le_card hsub
    have hpref' := hpref m hmL
    rw [sup_eq_min hmono J hJne]
    exact le_trans hcard hpref'

end Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.PrefixCriterion

