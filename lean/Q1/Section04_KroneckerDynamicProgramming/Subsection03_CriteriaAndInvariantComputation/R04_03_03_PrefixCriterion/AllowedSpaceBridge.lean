import Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.R04_03_01_AllowedSections.Main
import Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.R04_03_03_PrefixCriterion.PinnedPrefixColumns
import Q1.Section04_KroneckerDynamicProgramming.Tools.RankDrop

/-!
# Prefix criteria for the coordinate allowed-section family

This file bridges the abstract pointwise criteria of 04.03.03 to the concrete
coordinate model of allowed sections from 04.03.01 (`allowedSectionFamily`).
-/

namespace Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.PrefixCriterion

open Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.AllowedSections
open Module Matrix Polynomial

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- For an antitone family, the supremum over a nonempty subset is the fibre
at the minimal degree. -/
private lemma sup_finset_eq_min {ι : Type*} (V : ℕ → Submodule K W)
    (hmono : ∀ a b, a ≤ b → V b ≤ V a) (J : Finset ι) (hJ : J.Nonempty)
    (d : ι → ℕ) :
    J.sup (fun i => V (d i)) = V ((J.image d).min' (hJ.image d)) := by
  classical
  let m := (J.image d).min' (hJ.image d)
  apply le_antisymm
  · rw [Finset.sup_le_iff]
    intro i hi
    have hmle : m ≤ d i :=
      Finset.min'_le (J.image d) (d i) (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
    exact hmono m (d i) hmle
  · obtain ⟨i0, hi0, hd0⟩ :=
      Finset.mem_image.mp (Finset.min'_mem (J.image d) (hJ.image d))
    have hle : V (d i0) ≤ J.sup (fun i => V (d i)) :=
      Finset.le_sup (f := fun i => V (d i)) hi0
    simpa [m, hd0] using hle

/-- The pointwise Hall condition in terms of subset sums is equivalent to the
capacity inequalities for every prefix cut. -/
theorem pointwiseHall_iff_capacity {X : Type*} [Nonempty X] {m : ℕ}
    (d : Fin m → ℕ) (V : X → ℕ → Submodule K W)
    (hmono : ∀ x a b, a ≤ b → V x b ≤ V x a) :
    PointwiseHall V d ↔
      ∀ e, (Finset.univ.filter (fun i => e ≤ d i)).card ≤ pointwiseCapacity V e := by
  constructor
  · intro hhall
    have hhall' : ∀ x (J : Finset (Fin m)) (hJ : J.Nonempty),
        J.card ≤ finrank K ↥(V x ((J.image d).min' (hJ.image d))) := by
      intro x J hJ
      rw [← sup_finset_eq_min (V x) (hmono x) J hJ d]
      exact hhall x J
    exact (pointwise_hall_iff_capacity d V hmono).mp hhall'
  · intro hcap
    have hhall' := (pointwise_hall_iff_capacity d V hmono).mpr hcap
    intro x J
    by_cases hJ : J.Nonempty
    · rw [sup_finset_eq_min (V x) (hmono x) J hJ d]
      exact hhall' x J hJ
    · have hJ0 : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJ
      simp [hJ0]

/-- Claim 3.3 for the coordinate allowed-section family. -/
theorem allowedSection_pointwiseHall_iff_capacity {rows : ℕ} {m : ℕ}
    (a : Fin rows → ℕ) (P : Submodule ℂ (Fin rows → Polynomial ℂ))
    (d : Fin m → ℕ) :
    PointwiseHall (allowedSectionFamily a P) d ↔
      ∀ e, (Finset.univ.filter (fun i => e ≤ d i)).card ≤
        pointwiseCapacity (allowedSectionFamily a P) e := by
  apply pointwiseHall_iff_capacity
  intro x e₁ e₂ he
  exact pinnedEvaluation_image_antitone a P x he

/-- Claim 3.4 (prefix tightness) for the coordinate allowed-section family. -/
theorem allowedSection_pointwiseTight_prefix_iff {rows : ℕ} {m : ℕ}
    (a : Fin rows → ℕ) (P : Submodule ℂ (Fin rows → Polynomial ℂ))
    (d : Fin m → ℕ) (hd : ∀ i j : Fin m, i ≤ j → d j ≤ d i) (j : Fin m) :
    PointwiseTight (allowedSectionFamily a P) d (Finset.Iic j) ↔
      pointwiseMaxRank (allowedSectionFamily a P) (d j) = j.val + 1 := by
  apply pointwiseTight_prefix_iff
  · intro x e₁ e₂ he
    exact pinnedEvaluation_image_antitone a P x he
  · exact hd

/-- Claim 3.4 (general tight sets) for the coordinate allowed-section family. -/
theorem allowedSection_pointwiseTight_iff_prefix {rows : ℕ} {m : ℕ}
    (a : Fin rows → ℕ) (P : Submodule ℂ (Fin rows → Polynomial ℂ))
    (d : Fin m → ℕ) (hd : ∀ i j : Fin m, i ≤ j → d j ≤ d i)
    (hHall : PointwiseHall (allowedSectionFamily a P) d)
    (J : Finset (Fin m)) (hJ : J.Nonempty) :
    PointwiseTight (allowedSectionFamily a P) d J ↔
      ∃ j : Fin m, J = Finset.Iic j ∧
        pointwiseMaxRank (allowedSectionFamily a P) (d j) = j.val + 1 := by
  exact pointwiseTight_iff_prefix (allowedSectionFamily a P) d
    (fun x e₁ e₂ he => pinnedEvaluation_image_antitone a P x he)
    hd hHall J hJ

/-- Claim 3.5 for the coordinate allowed-section family. -/
theorem allowedSection_pointwise_eq_of_capacity_ge_and_max_eq {rows : ℕ}
    (a : Fin rows → ℕ) (P : Submodule ℂ (Fin rows → Polynomial ℂ)) (e j : ℕ)
    (hmin : j ≤ pointwiseCapacity (allowedSectionFamily a P) e)
    (hmax : pointwiseMaxRank (allowedSectionFamily a P) e = j) :
    ∀ x : Option ℂ, Module.finrank ℂ (allowedSectionFamily a P x e) = j := by
  exact pointwise_eq_of_capacity_ge_and_max_eq (allowedSectionFamily a P) e j hmin hmax

/-- Claim 3.2 at a finite base point: independent representatives at one
affine point lift to sections independent at all but finitely many affine
points. -/
theorem exists_genericIndependent_sections_of_independent_at_finite {rows m : ℕ}
    (a : Fin rows → ℕ) (P : Submodule ℂ (Fin rows → Polynomial ℂ))
    (d : Fin m → ℕ) (x0 : ℂ)
    (h : ∃ c : (i : Fin m) → (Fin rows → ℂ),
      (∀ i, c i ∈ allowedSectionFamily a P (some x0) (d i)) ∧
      LinearIndependent ℂ c) :
    ∃ v : (i : Fin m) → (Fin rows → Polynomial ℂ),
      (∀ i, v i ∈ pinnedSectionSpace a P (d i)) ∧
      ∃ E : Finset (Option ℂ), ∀ x : Option ℂ, x ∉ E →
        LinearIndependent ℂ (fun i => pinnedEvaluation a (d i) x (v i)) := by
  classical
  rcases h with ⟨c, hc, hcLI⟩
  let v : (i : Fin m) → (Fin rows → Polynomial ℂ) :=
    fun i => Classical.choose (Submodule.mem_map.mp (hc i))
  have hv_mem : ∀ i, v i ∈ pinnedSectionSpace a P (d i) := by
    intro i
    exact (Classical.choose_spec (Submodule.mem_map.mp (hc i))).1
  have hv_eval : ∀ i, pinnedEvaluation a (d i) (some x0) (v i) = c i := by
    intro i
    exact (Classical.choose_spec (Submodule.mem_map.mp (hc i))).2
  let M : Matrix (Fin rows) (Fin m) (Polynomial ℂ) := fun r i => v i r
  have hcol (x : ℂ) :
      (fun i : Fin m => (M.map (Polynomial.eval x)).col i) =
        fun i => pinnedEvaluation a (d i) (some x) (v i) := by
    funext i r
    change (Polynomial.eval x) (M r i) =
      (pinnedEvaluation a (d i) (some x) (v i)) r
    simp [M, pinnedEvaluation, Polynomial.coe_aeval_eq_eval]
  have hcolLI0 :
      LinearIndependent ℂ (fun i : Fin m => (M.map (Polynomial.eval x0)).col i) := by
    rw [hcol x0]
    have hfun : (fun i : Fin m => pinnedEvaluation a (d i) (some x0) (v i)) = c :=
      funext hv_eval
    rw [hfun]
    exact hcLI
  have hrank0 : (M.map (Polynomial.eval x0)).rank = m := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hcolLI0,
      Fintype.card_fin]
  have hfinite : {x : ℂ | (M.map (Polynomial.eval x)).rank < m}.Finite :=
    Q1.Section04_KroneckerDynamicProgramming.Tools.RankDrop.finite_low_rank_frequencies
      (r := m) M ⟨x0, by rw [hrank0]⟩
  have hgood : ∀ x : ℂ, x ∉ hfinite.toFinset →
      LinearIndependent ℂ (fun i => pinnedEvaluation a (d i) (some x) (v i)) := by
    intro x hx
    have hnotbad : ¬ (M.map (Polynomial.eval x)).rank < m := by
      intro hbad
      exact hx (hfinite.mem_toFinset.mpr hbad)
    have hrank : (M.map (Polynomial.eval x)).rank = m := by
      apply le_antisymm
      · simpa using Matrix.rank_le_card_width (M.map (Polynomial.eval x))
      · exact Nat.le_of_not_gt hnotbad
    have hcolLI :
        LinearIndependent ℂ (fun i : Fin m => (M.map (Polynomial.eval x)).col i) := by
      rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank,
        ← Matrix.rank_eq_finrank_span_cols]
      exact hrank.symm
    rw [hcol x] at hcolLI
    exact hcolLI
  refine ⟨v, hv_mem, insert none (hfinite.toFinset.image some), ?_⟩
  intro x hx
  cases x with
  | none => simp at hx
  | some z =>
      have hz : z ∉ hfinite.toFinset := by
        intro hz
        apply hx
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hz)
      exact hgood z hz

end Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.PrefixCriterion
