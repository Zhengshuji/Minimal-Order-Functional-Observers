import Mathlib
import Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.R04_03_03_PrefixCriterion.PinnedPrefix


/-!
# Pointwise Hall = prefix conditions, with repeated degrees

The DP (`PINNED_SPLITTING_DP.md`) chooses a multiset of columns, so the same
degree may occur several times.  Model the columns by a finite type `ι` with a
degree map `d : ι → ℕ` and allowed spaces `V e` decreasing in `e`.

Hall for every subset of columns is equivalent to the prefix counts

  `finrank (V e) ≥ #{i : e ≤ d i}`    for every `e`.

This is the multiplicity-aware version of `PinnedPrefix.hall_iff_prefix`.
-/

namespace Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.PrefixCriterion

open Module

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- Hall for every subset of columns is equivalent to the prefix counts, where
columns are indexed by a finite type and carry a degree `d i`. -/
theorem hall_iff_prefix_columns {ι : Type*} [Fintype ι] (d : ι → ℕ)
    {V : ℕ → Submodule K W} (hmono : ∀ a b, a ≤ b → V b ≤ V a) :
    (∀ (J : Finset ι) (hJ : J.Nonempty),
      J.card ≤ finrank K (V ((J.image d).min' (hJ.image d)) : Submodule K W)) ↔
      (∀ e : ℕ, (Finset.univ.filter (fun i => e ≤ d i)).card ≤ finrank K (V e)) := by
  classical
  constructor
  · intro hhall e
    let J : Finset ι := Finset.univ.filter (fun i => e ≤ d i)
    by_cases hJ : J.Nonempty
    · have h := hhall J hJ
      have hmin : e ≤ (J.image d).min' (hJ.image d) :=
        Finset.le_min' (J.image d) (hJ.image d) e (by
          intro a ha
          rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
          exact (Finset.mem_filter.mp hi).2)
      have hle : V ((J.image d).min' (hJ.image d)) ≤ V e := hmono e _ hmin
      have hfr : finrank K (V ((J.image d).min' (hJ.image d)) : Submodule K W)
          ≤ finrank K (V e) := Submodule.finrank_mono hle
      exact le_trans h hfr
    · have hempty : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJ
      change J.card ≤ finrank K (V e)
      simp [hempty]
  · intro hpref J hJ
    let m := (J.image d).min' (hJ.image d)
    have hmJ : m ∈ J.image d := Finset.min'_mem _ _
    have hsub : J ⊆ Finset.univ.filter (fun i => m ≤ d i) := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)⟩
    have hcard : J.card ≤ (Finset.univ.filter (fun i => m ≤ d i)).card :=
      Finset.card_le_card hsub
    have h := hpref m
    exact le_trans hcard h

/-- The minimum fibre dimension is attained even for an infinite frequency
type, because its values are natural numbers. -/
noncomputable def pointwiseCapacity {X : Type*} [Nonempty X]
    (V : X → ℕ → Submodule K W) (e : ℕ) : ℕ := by
  classical
  exact Nat.find (show ∃ n, ∃ x, finrank K ↥(V x e) = n from
    ⟨_, Classical.choice ‹Nonempty X›, rfl⟩)

theorem pointwiseCapacity_spec {X : Type*} [Nonempty X]
    (V : X → ℕ → Submodule K W) (e : ℕ) :
    (∃ x, finrank K ↥(V x e) = pointwiseCapacity V e) ∧
      ∀ x, pointwiseCapacity V e ≤ finrank K ↥(V x e) := by
  classical
  have hex : ∃ n, ∃ x, finrank K ↥(V x e) = n :=
    ⟨_, Classical.choice ‹Nonempty X›, rfl⟩
  change (∃ x, finrank K ↥(V x e) = Nat.find hex) ∧
    ∀ x, Nat.find hex ≤ finrank K ↥(V x e)
  exact ⟨Nat.find_spec hex, fun x => Nat.find_min' hex ⟨x, rfl⟩⟩

/-- Simultaneous pointwise Hall tests reduce to one minimum capacity profile. -/
theorem pointwise_hall_iff_capacity {X ι : Type*} [Nonempty X] [Fintype ι]
    (d : ι → ℕ) (V : X → ℕ → Submodule K W)
    (hmono : ∀ x a b, a ≤ b → V x b ≤ V x a) :
    (∀ x (J : Finset ι) (hJ : J.Nonempty),
      J.card ≤ finrank K ↥(V x ((J.image d).min' (hJ.image d)))) ↔
      ∀ e, (Finset.univ.filter (fun i => e ≤ d i)).card ≤ pointwiseCapacity V e := by
  constructor
  · intro h e
    obtain ⟨x, hx⟩ := (pointwiseCapacity_spec V e).1
    rw [← hx]
    exact (hall_iff_prefix_columns d (hmono x)).mp (h x) e
  · intro h x
    exact (hall_iff_prefix_columns d (hmono x)).mpr
      (fun e => (h e).trans ((pointwiseCapacity_spec V e).2 x))

end Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.PrefixCriterion

