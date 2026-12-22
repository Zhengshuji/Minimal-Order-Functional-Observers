import Q1.Foundations.Interfaces
import Q1.Observer.Lifting.Main
import Q1.Algorithm.BinarySearch.Main

namespace Q1.Foundations
open Q1.Observer.Model Q1.Observer.Variants Q1.Observer.Optimization
open Q1.Observer.Lifting Q1.Algorithm.BinarySearch

theorem integerSearch_correct : integerSearch_correct_statement := by
  intro n p r0 D accept a b ha hdec
  dsimp only
  unfold integerSearch
  split
  · refine ⟨iff_of_true rfl ?_, ?_, Nat.zero_le _⟩
    · rintro ⟨q, h₁, h₂, _⟩
      omega
    · intro m hm
      cases hm
  · have h := binarySearchMINDEC_spec D accept (lo := a.toNat) (hi := b.toNat)
      (by omega) hdec
    have hlen : (b - a + 1).toNat = b.toNat - a.toNat + 1 := by omega
    have left (q : ℕ) : a ≤ (q : ℤ) ↔ a.toNat ≤ q := by omega
    have right (q : ℕ) : (q : ℤ) ≤ b ↔ q ≤ b.toNat := by omega
    simpa only [left, right, hlen] using h

private theorem minZero {s : Set ℕ} (hz : 0 ∈ s) : minOfNatSet s = 0 := by
  classical
  have h : ∃ n, n ∈ s := ⟨0, hz⟩
  unfold minOfNatSet
  rw [dif_pos h, Nat.eq_zero_of_le_zero (Nat.find_min' h hz)]
  rfl

theorem freeMinimum : freeMinimum_statement := by
  intro n p A C
  obtain ⟨R, hR⟩ := fullFree_rankZero A C
  exact ⟨minZero (s := feasibleRowCounts (fullFreeData A C)) ⟨le_rfl, R, hR.1⟩,
    minZero (s := {q | ModelFeasible .full (fullFreeData A C) q}) ⟨le_rfl, R, hR⟩⟩

theorem fullRankExtension : fullRankExtension_statement :=
  @Q1.Observer.Existence.feasible_of_full_row_rank

theorem slotAnswer : slotAnswer_statement := by
  intro n p r0 D hr
  cases h : OPT D with
  | top =>
    exact ⟨none, ⟨rfl, fun q R hv => OPT_FIND_correct_top D hr h ⟨q, R, hv⟩⟩, by simp⟩
  | coe q =>
    have hmin : qMin D = (q : WithTop ℕ) := (OPT_eq_MINDEC D hr).symm.trans h
    have hex : ∃ x, Feasible D x := by
      by_contra hno
      have ht := (qMin_eq_top_iff D).mpr hno
      rw [hmin] at ht
      simp at ht
    have hq : q = firstFeasible D hex := by
      have e : (q : WithTop ℕ) = (firstFeasible D hex : WithTop ℕ) :=
        hmin.symm.trans (qMin_eq_find D hex)
      exact_mod_cast e
    have hf : Feasible D q := by rw [hq]; exact feasible_firstFeasible D hex
    obtain ⟨hle, R, hv⟩ := hf
    refine ⟨some ⟨q, R⟩, ⟨rfl, hle, hv⟩, ?_⟩
    intro k S e
    cases e
    exact (OPT_FIND_correct D hr q h).1 R ⟨hle, hv⟩

theorem modelAnswer : modelAnswer_statement := by
  intro n p r0 μ D hr
  obtain ⟨yes, no⟩ := OPT_FIND_mu_correct μ D hr
  cases h : OPT_mu μ D with
  | top => exact ⟨none, ⟨rfl, fun q R hv => no h q ⟨R, hv⟩⟩, by simp⟩
  | coe q =>
    obtain ⟨⟨R, hv⟩, hall⟩ := yes q h
    refine ⟨some ⟨q, R⟩, ⟨rfl, hv⟩, ?_⟩
    intro k S e
    cases e
    exact (hall R hv).1

end Q1.Foundations
