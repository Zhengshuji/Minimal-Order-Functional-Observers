import Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.R04_03_04_SaturationDegree.MinorGcd
import Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.R04_03_04_SaturationDegree.QuotientRank

/-!
# Infinity truncation in the diagonal local Smith model

For a diagonal local Smith form with vanishing orders `ν_i`, this file
combines the diagonal determinantal-divisor identification with the quotient
rank formula to state Claim 3.10 with `infinityVanishingOrder` on the left.
-/

namespace Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.SaturationDegree

open Matrix Polynomial

/-- Claim 3.10 in the diagonal local Smith model: truncating at
`N = g D₀ + 1` gives `v∞ = g N - rank`. -/
theorem infinityTruncation_diagonal_vanishingOrder {K : Type*} [Field K] [DecidableEq K]
    {g D0 : ℕ} (ν : Fin g → ℕ) (hD : ∀ i, ν i ≤ D0) :
    infinityVanishingOrder g
        (Matrix.diagonal (fun i : Fin g => (Polynomial.X : Polynomial K) ^ (ν i))) =
      g * (g * D0 + 1) -
        Module.finrank K
          (LinearMap.piMap (fun i : Fin g =>
            LinearMap.mulLeft K
              (AdjoinRoot.mk ((Polynomial.X : Polynomial K) ^ (g * D0 + 1))
                ((Polynomial.X : Polynomial K) ^ (ν i))))).range := by
  classical
  let N : ℕ := g * D0 + 1
  have hν : ∀ i, ν i ≤ N := by
    intro i
    by_cases hg : g = 0
    · subst g
      exact Fin.elim0 i
    · have hgpos : 0 < g := Nat.pos_of_ne_zero hg
      have hg1 : 1 ≤ g := Nat.succ_le_of_lt hgpos
      have hD0le : D0 ≤ g * D0 := by
        simpa using Nat.mul_le_mul_right D0 hg1
      exact Nat.le_trans (hD i) (Nat.le_trans hD0le (Nat.le_succ (g * D0)))
  have hprod : (∏ i : Fin g, (Polynomial.X : Polynomial K) ^ (ν i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ Polynomial.X_ne_zero)
  have hvo : infinityVanishingOrder g
      (Matrix.diagonal (fun i : Fin g => (Polynomial.X : Polynomial K) ^ (ν i))) =
      ∑ i : Fin g, ν i := by
    rw [infinityVanishingOrder_diagonal _ hprod]
    simp [Polynomial.natTrailingDegree_X_pow]
  have hsum_le : ∑ i : Fin g, ν i ≤ g * N := by
    calc
      ∑ i : Fin g, ν i ≤ ∑ i : Fin g, N := Finset.sum_le_sum (fun i _ => hν i)
      _ = g * N := by simp
  have hrank := infinityTruncation_diagonal (K := K) (g := g) (D0 := D0) ν hD
  calc
    infinityVanishingOrder g
        (Matrix.diagonal (fun i : Fin g => (Polynomial.X : Polynomial K) ^ (ν i)))
        = ∑ i : Fin g, ν i := hvo
    _ = g * N - (g * N - ∑ i : Fin g, ν i) :=
          (Nat.sub_sub_self hsum_le).symm
    _ = g * (g * D0 + 1) -
          Module.finrank K
            (LinearMap.piMap (fun i : Fin g =>
              LinearMap.mulLeft K
                (AdjoinRoot.mk ((Polynomial.X : Polynomial K) ^ (g * D0 + 1))
                  ((Polynomial.X : Polynomial K) ^ (ν i))))).range := by
          rw [hrank]

end Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.SaturationDegree
