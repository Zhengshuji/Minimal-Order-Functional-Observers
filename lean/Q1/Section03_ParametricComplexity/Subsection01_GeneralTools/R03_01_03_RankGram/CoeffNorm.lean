import Mathlib

open Matrix Polynomial

namespace Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.RankGram.CoeffNorm

/-- Sum of absolute values of the coefficients of an integer polynomial. -/
def coeffNorm (p : ℤ[X]) : ℕ :=
  p.sum (fun _ a => a.natAbs)

lemma coeffNorm_zero : coeffNorm 0 = 0 := by
  simp [coeffNorm]

lemma coeffNorm_neg (p : ℤ[X]) : coeffNorm (-p) = coeffNorm p := by
  simp [coeffNorm, Polynomial.sum_def]

lemma coeffNorm_monomial (n : ℕ) (a : ℤ) :
    coeffNorm (Polynomial.monomial n a) = a.natAbs := by
  simp [coeffNorm]

lemma coeffNorm_one : coeffNorm 1 = 1 := by
  simpa using coeffNorm_monomial 0 1

lemma coeffNorm_add_le (p q : ℤ[X]) :
    coeffNorm (p + q) ≤ coeffNorm p + coeffNorm q := by
  classical
  have hsub : (p + q).support ⊆ p.support ∪ q.support := by
    intro n hn
    by_contra h
    simp only [Finset.mem_union, not_or] at h
    have hp : p.coeff n = 0 := by
      by_contra hc
      exact h.1 (Polynomial.mem_support_iff.mpr hc)
    have hq : q.coeff n = 0 := by
      by_contra hc
      exact h.2 (Polynomial.mem_support_iff.mpr hc)
    have : (p + q).coeff n = 0 := by simp [hp, hq]
    exact (Polynomial.mem_support_iff.mp hn) this
  have hL : coeffNorm (p + q) =
      ∑ n ∈ p.support ∪ q.support, ((p + q).coeff n).natAbs := by
    rw [coeffNorm, Polynomial.sum_eq_of_subset (f := fun (_ : ℕ) (a : ℤ) => a.natAbs) (by intro; rfl) hsub]
  have hpU : coeffNorm p =
      ∑ n ∈ p.support ∪ q.support, (p.coeff n).natAbs := by
    rw [coeffNorm, Polynomial.sum_eq_of_subset (f := fun (_ : ℕ) (a : ℤ) => a.natAbs) (by intro; rfl)
      (Finset.subset_union_left)]
  have hqU : coeffNorm q =
      ∑ n ∈ p.support ∪ q.support, (q.coeff n).natAbs := by
    rw [coeffNorm, Polynomial.sum_eq_of_subset (f := fun (_ : ℕ) (a : ℤ) => a.natAbs) (by intro; rfl)
      (Finset.subset_union_right)]
  calc
    coeffNorm (p + q) =
        ∑ n ∈ p.support ∪ q.support, ((p + q).coeff n).natAbs := hL
    _ ≤ ∑ n ∈ p.support ∪ q.support, ((p.coeff n).natAbs + (q.coeff n).natAbs) := by
          apply Finset.sum_le_sum
          intro n hn
          rw [Polynomial.coeff_add]
          exact Int.natAbs_add_le _ _
    _ = (∑ n ∈ p.support ∪ q.support, (p.coeff n).natAbs) +
          (∑ n ∈ p.support ∪ q.support, (q.coeff n).natAbs) := by
          rw [Finset.sum_add_distrib]
    _ = coeffNorm p + coeffNorm q := by
          rw [← hpU, ← hqU]

lemma coeffNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) :
    coeffNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffNorm_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (coeffNorm_add_le (f a) (∑ i ∈ s, f i)).trans (add_le_add (le_refl _) ih)

lemma coeffNorm_mul_le (p q : ℤ[X]) :
    coeffNorm (p * q) ≤ coeffNorm p * coeffNorm q := by
  rw [Polynomial.mul_eq_sum_sum]
  calc
    coeffNorm (∑ i ∈ p.support, q.sum fun j a => monomial (i + j) (p.coeff i * a))
        ≤ ∑ i ∈ p.support,
            coeffNorm (q.sum fun j a => monomial (i + j) (p.coeff i * a)) := by
          exact coeffNorm_sum_le _ _
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support,
          (p.coeff i).natAbs * (q.coeff j).natAbs := by
          apply Finset.sum_le_sum
          intro i hi
          rw [Polynomial.sum_def]
          calc
            coeffNorm (∑ j ∈ q.support, monomial (i + j) (p.coeff i * q.coeff j))
                ≤ ∑ j ∈ q.support,
                    coeffNorm (monomial (i + j) (p.coeff i * q.coeff j)) := by
                  exact coeffNorm_sum_le _ _
            _ = ∑ j ∈ q.support, (p.coeff i).natAbs * (q.coeff j).natAbs := by
                  apply Finset.sum_congr rfl
                  intro j hj
                  rw [coeffNorm_monomial, Int.natAbs_mul]
    _ = coeffNorm p * coeffNorm q := by
          rw [coeffNorm, coeffNorm, Polynomial.sum_def, Polynomial.sum_def]
          rw [Finset.sum_mul_sum]

lemma coeffNorm_prod_le {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) :
    coeffNorm (∏ i ∈ s, f i) ≤ ∏ i ∈ s, coeffNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffNorm_one]
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      calc
        coeffNorm (f a * ∏ i ∈ s, f i) ≤
            coeffNorm (f a) * coeffNorm (∏ i ∈ s, f i) :=
          coeffNorm_mul_le _ _
        _ ≤ coeffNorm (f a) * ∏ i ∈ s, coeffNorm (f i) :=
          Nat.mul_le_mul_left _ ih

lemma coeffNorm_sign_mul_le {t : ℕ} (σ : Equiv.Perm (Fin t)) (p : ℤ[X]) :
    coeffNorm ((((Equiv.Perm.sign σ : ℤ) : ℤ[X])) * p) ≤ coeffNorm p := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simp [h]
  · simp [h, coeffNorm_neg]

theorem coeffNorm_det_submatrix_le {m n t : ℕ}
    (E : Matrix (Fin m) (Fin n) ℤ[X]) (Emax : ℕ)
    (hE : ∀ i j, coeffNorm (E i j) ≤ Emax)
    (r : Fin t → Fin m) (c : Fin t → Fin n) :
    coeffNorm ((E.submatrix r c).det) ≤ t.factorial * Emax ^ t := by
  classical
  let M : Matrix (Fin t) (Fin t) ℤ[X] := E.submatrix r c
  have hdet : coeffNorm M.det ≤
      ∑ σ : Equiv.Perm (Fin t), coeffNorm (∏ i, M (σ i) i) := by
    rw [Matrix.det_apply']
    calc
      coeffNorm (∑ σ : Equiv.Perm (Fin t),
          (((Equiv.Perm.sign σ : ℤ) : ℤ[X]) * ∏ i, M (σ i) i))
          ≤ ∑ σ : Equiv.Perm (Fin t),
              coeffNorm ((((Equiv.Perm.sign σ : ℤ) : ℤ[X]) * ∏ i, M (σ i) i)) := by
            exact coeffNorm_sum_le _ _
      _ ≤ ∑ σ : Equiv.Perm (Fin t), coeffNorm (∏ i, M (σ i) i) := by
            apply Finset.sum_le_sum
            intro σ hσ
            exact coeffNorm_sign_mul_le σ _
  have hprod : ∀ σ : Equiv.Perm (Fin t),
      coeffNorm (∏ i, M (σ i) i) ≤ Emax ^ t := by
    intro σ
    calc
      coeffNorm (∏ i, M (σ i) i)
          ≤ ∏ i : Fin t, coeffNorm (M (σ i) i) := by
            simpa using coeffNorm_prod_le (Finset.univ : Finset (Fin t))
              (fun i => M (σ i) i)
      _ ≤ ∏ i : Fin t, Emax := by
            apply Finset.prod_le_prod
            intro i hi
            exact hE (r (σ i)) (c i)
      _ = Emax ^ t := by simp
  calc
    coeffNorm M.det ≤ ∑ σ : Equiv.Perm (Fin t), Emax ^ t := by
      exact hdet.trans (Finset.sum_le_sum (by intro σ hσ; exact hprod σ))
    _ = t.factorial * Emax ^ t := by
      rw [Finset.sum_const, Finset.card_univ]
      have hcard : Fintype.card (Equiv.Perm (Fin t)) = t.factorial := by
        rw [Fintype.card_perm, Fintype.card_fin]
      rw [hcard]
      simp

end Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.RankGram.CoeffNorm
