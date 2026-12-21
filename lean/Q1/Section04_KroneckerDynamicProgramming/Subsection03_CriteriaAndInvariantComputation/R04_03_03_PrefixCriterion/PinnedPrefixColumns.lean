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

/-- The maximum fibre dimension is attained even for an infinite frequency
type, because its values are natural numbers bounded by the ambient
dimension. -/
noncomputable def pointwiseMaxRank {X : Type*} [Nonempty X]
    (V : X → ℕ → Submodule K W) (e : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (fun n => ∃ x, finrank K ↥(V x e) = n) (finrank K W)

theorem pointwiseMaxRank_spec {X : Type*} [Nonempty X]
    (V : X → ℕ → Submodule K W) (e : ℕ) :
    (∃ x, finrank K ↥(V x e) = pointwiseMaxRank V e) ∧
      ∀ x, finrank K ↥(V x e) ≤ pointwiseMaxRank V e := by
  classical
  let P : ℕ → Prop := fun n => ∃ x, finrank K ↥(V x e) = n
  have hbound (x : X) : finrank K ↥(V x e) ≤ finrank K W :=
    Submodule.finrank_le _
  have hspec : P (Nat.findGreatest P (finrank K W)) :=
    Nat.findGreatest_spec (P := P)
      (hbound (Classical.choice ‹Nonempty X›))
      ⟨Classical.choice ‹Nonempty X›, rfl⟩
  exact ⟨hspec, fun x => Nat.le_findGreatest (P := P) (hbound x) ⟨x, rfl⟩⟩

theorem pointwiseCapacity_le_pointwiseMaxRank {X : Type*} [Nonempty X]
    (V : X → ℕ → Submodule K W) (e : ℕ) :
    pointwiseCapacity V e ≤ pointwiseMaxRank V e := by
  obtain ⟨x, hx⟩ := (pointwiseCapacity_spec V e).1
  rw [← hx]
  exact (pointwiseMaxRank_spec V e).2 x

/-- If the minimum capacity is at least `j` and the maximum rank is exactly
`j`, then every fibre has rank exactly `j` (Claim 3.5). -/
theorem pointwise_eq_of_capacity_ge_and_max_eq {X : Type*} [Nonempty X]
    (V : X → ℕ → Submodule K W) (e j : ℕ)
    (hmin : j ≤ pointwiseCapacity V e)
    (hmax : pointwiseMaxRank V e = j) :
    ∀ x, finrank K ↥(V x e) = j := by
  intro x
  have hcap : pointwiseCapacity V e ≤ finrank K ↥(V x e) :=
    (pointwiseCapacity_spec V e).2 x
  have h1 : j ≤ finrank K ↥(V x e) := le_trans hmin hcap
  have h2 : finrank K ↥(V x e) ≤ j := by
    rw [← hmax]
    exact (pointwiseMaxRank_spec V e).2 x
  omega

/-- Maximum fibre dimension of an arbitrary family of fibres. -/
noncomputable def pointwiseMaxRankSub {X : Type*} [Nonempty X]
    (F : X → Submodule K W) : ℕ := by
  classical
  exact Nat.findGreatest (fun n => ∃ x, finrank K ↥(F x) = n) (finrank K W)

@[simp] theorem pointwiseMaxRank_eq_sub {X : Type*} [Nonempty X]
    (V : X → ℕ → Submodule K W) (e : ℕ) :
    pointwiseMaxRank V e = pointwiseMaxRankSub (fun x => V x e) := rfl

/-- Pointwise Hall condition for a finite ordered degree sequence. -/
def PointwiseHall {X : Type*} [Nonempty X] {m : ℕ}
    (V : X → ℕ → Submodule K W) (d : Fin m → ℕ) : Prop :=
  ∀ x (J : Finset (Fin m)),
    J.card ≤ finrank K ↥(J.sup (fun i => V x (d i)))

/-- A nonempty label set is tight if its maximal pointwise fibre dimension is
its cardinality. -/
noncomputable def PointwiseTight {X : Type*} [Nonempty X] {m : ℕ}
    (V : X → ℕ → Submodule K W) (d : Fin m → ℕ) (J : Finset (Fin m)) : Prop :=
  pointwiseMaxRankSub (fun x => J.sup (fun i => V x (d i))) = J.card

/-- For a nonempty `J` whose largest index is `j`, the sum of the fibres over
`J` is the fibre at degree `d j`. -/
theorem sup_finset_eq_of_max {X : Type*} [Nonempty X] {m : ℕ}
    (V : X → ℕ → Submodule K W) (d : Fin m → ℕ)
    (hmono : ∀ x a b, a ≤ b → V x b ≤ V x a)
    (hd : ∀ i j : Fin m, i ≤ j → d j ≤ d i)
    (J : Finset (Fin m)) (hJ : J.Nonempty) :
    (fun x => J.sup (fun i => V x (d i))) =
      fun x => V x (d (J.max' hJ)) := by
  funext x
  apply le_antisymm
  · exact (Finset.sup_le_iff).mpr (fun i hi =>
      hmono x (d (J.max' hJ)) (d i)
        (hd i (J.max' hJ) (by simpa using Finset.le_max' J i hi)))
  · exact Finset.le_sup (f := fun i => V x (d i)) (Finset.max'_mem J hJ)

/-- The sum of the fibres over the prefix `{i ≤ j}` is the fibre at degree `d j`. -/
theorem sup_prefix_eq {X : Type*} [Nonempty X] {m : ℕ}
    (V : X → ℕ → Submodule K W) (d : Fin m → ℕ)
    (hmono : ∀ x a b, a ≤ b → V x b ≤ V x a)
    (hd : ∀ i j : Fin m, i ≤ j → d j ≤ d i) (j : Fin m) :
    (fun x => (Finset.Iic j).sup (fun i => V x (d i))) =
      fun x => V x (d j) := by
  funext x
  apply le_antisymm
  · exact (Finset.sup_le_iff).mpr (fun i hi =>
      hmono x (d j) (d i) (hd i j (Finset.mem_Iic.mp hi)))
  · exact Finset.le_sup (f := fun i => V x (d i))
      (Finset.mem_Iic.mpr le_rfl)

/-- A prefix is tight iff its maximal fibre dimension equals its length
(Claim 3.4). -/
theorem pointwiseTight_prefix_iff {X : Type*} [Nonempty X] {m : ℕ}
    (V : X → ℕ → Submodule K W) (d : Fin m → ℕ)
    (hmono : ∀ x a b, a ≤ b → V x b ≤ V x a)
    (hd : ∀ i j : Fin m, i ≤ j → d j ≤ d i) (j : Fin m) :
    PointwiseTight V d (Finset.Iic j) ↔
      pointwiseMaxRank V (d j) = j.val + 1 := by
  unfold PointwiseTight
  rw [sup_prefix_eq V d hmono hd j, Fin.card_Iic j,
    pointwiseMaxRank_eq_sub V (d j)]

/-- Under pointwise Hall, a nonempty tight set is necessarily a prefix, and it
is tight exactly when its maximal fibre dimension is its length
(Claim 3.4). -/
theorem pointwiseTight_iff_prefix {X : Type*} [Nonempty X] {m : ℕ}
    (V : X → ℕ → Submodule K W) (d : Fin m → ℕ)
    (hmono : ∀ x a b, a ≤ b → V x b ≤ V x a)
    (hd : ∀ i j : Fin m, i ≤ j → d j ≤ d i)
    (hHall : PointwiseHall V d)
    (J : Finset (Fin m)) (hJ : J.Nonempty) :
    PointwiseTight V d J ↔
      ∃ j : Fin m, J = Finset.Iic j ∧
        pointwiseMaxRank V (d j) = j.val + 1 := by
  constructor
  · intro htight
    let j := J.max' hJ
    have hsup := sup_finset_eq_of_max V d hmono hd J hJ
    have hg : pointwiseMaxRank V (d j) = J.card := by
      unfold PointwiseTight at htight
      rw [hsup, ← pointwiseMaxRank_eq_sub] at htight
      exact htight
    have hcapLower : j.val + 1 ≤ pointwiseCapacity V (d j) := by
      obtain ⟨x0, hx0⟩ := (pointwiseCapacity_spec V (d j)).1
      have hx := hHall x0 (Finset.Iic j)
      rw [Fin.card_Iic j] at hx
      have hsupx := congrFun (sup_prefix_eq V d hmono hd j) x0
      rw [hsupx] at hx
      rwa [hx0] at hx
    have hcapMax : pointwiseCapacity V (d j) ≤ pointwiseMaxRank V (d j) :=
      pointwiseCapacity_le_pointwiseMaxRank V (d j)
    have hsub : J ⊆ Finset.Iic j :=
      fun i hi => Finset.mem_Iic.mpr (by simpa using Finset.le_max' J i hi)
    have hcardIic : (Finset.Iic j).card = j.val + 1 := Fin.card_Iic j
    have hJle : J.card ≤ j.val + 1 := by
      calc
        J.card ≤ (Finset.Iic j).card := Finset.card_le_card hsub
        _ = j.val + 1 := hcardIic
    have hcardeq : J.card = j.val + 1 := by omega
    have hgeq : pointwiseMaxRank V (d j) = j.val + 1 := by omega
    have hJeq : J = Finset.Iic j := by
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    exact ⟨j, hJeq, hgeq⟩
  · rintro ⟨j, hJeq, hg⟩
    subst J
    exact (pointwiseTight_prefix_iff V d hmono hd j).mpr hg

end Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.PrefixCriterion

