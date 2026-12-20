import Mathlib

open Polynomial

namespace Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.BezoutWindow

/-- A finite family of complex polynomials has no common complex root. -/
def NoCommonRoot {ι : Type*} (f : ι → ℂ[X]) : Prop :=
  ∀ z : ℂ, ∃ i, (f i).eval z ≠ 0

/-- The gcd of a finite complex-polynomial family is `1`. -/
theorem gcd_eq_one_iff_no_common_root {ι : Type*} [Fintype ι] (f : ι → ℂ[X]) :
    Finset.univ.gcd f = 1 ↔ NoCommonRoot f := by
  classical
  constructor
  · intro h z
    obtain ⟨g, hg⟩ := Finset.gcd_eq_sum_mul (Finset.univ : Finset ι) f
    have hsum : (∑ i, f i * g i) = 1 := hg.symm.trans h
    by_contra hcon
    push Not at hcon
    have hzero : (∑ i, f i * g i).eval z = 0 := by
      rw [Polynomial.eval_finsetSum]
      exact Finset.sum_eq_zero fun i _ => by rw [Polynomial.eval_mul, hcon i, zero_mul]
    rw [hsum, Polynomial.eval_one] at hzero
    exact one_ne_zero hzero
  · intro h
    set d : ℂ[X] := Finset.univ.gcd f with hd
    have hdvd : ∀ i, d ∣ f i := fun i => Finset.gcd_dvd (Finset.mem_univ i)
    have hdne : d ≠ 0 := by
      intro hzero
      have hall : ∀ i, f i = 0 := by
        rw [hd, Finset.gcd_eq_zero_iff] at hzero
        exact fun i => hzero i (Finset.mem_univ i)
      obtain ⟨i, hi⟩ := h 0
      exact hi (by rw [hall i]; simp)
    have hconst : d.natDegree = 0 := by
      by_contra hne
      have hpos : 0 < d.natDegree := Nat.pos_of_ne_zero hne
      have hdeg : 0 < d.degree := Polynomial.natDegree_pos_iff_degree_pos.mp hpos
      obtain ⟨z, hz⟩ := Complex.exists_root hdeg
      obtain ⟨i, hi⟩ := h z
      obtain ⟨q, hq⟩ := hdvd i
      have hz0 : d.eval z = 0 := hz
      rw [hq, Polynomial.eval_mul, hz0, zero_mul] at hi
      exact hi rfl
    have hdC : d = Polynomial.C (d.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hconst
    have hcoeff : d.coeff 0 ≠ 0 := by
      intro hc
      apply hdne
      rw [hdC, hc, Polynomial.C_0]
    have hunit : IsUnit (Polynomial.C (d.coeff 0)) :=
      Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hcoeff)
    have hnorm : normalize (Polynomial.C (d.coeff 0)) = 1 := normalize_eq_one.mpr hunit
    have hnormd : normalize d = d := by
      rw [hd]
      exact Finset.normalize_gcd
    rw [hdC] at hnormd
    have hC1 : Polynomial.C (d.coeff 0) = 1 := hnormd.symm.trans hnorm
    have : d = 1 := hdC.trans hC1
    simpa [hd] using this

end Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.BezoutWindow
