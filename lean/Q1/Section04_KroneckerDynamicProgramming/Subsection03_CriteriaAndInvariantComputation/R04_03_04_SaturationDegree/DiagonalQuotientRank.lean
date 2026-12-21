import Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.R04_03_04_SaturationDegree.MinorGcd
import Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.R04_03_04_SaturationDegree.QuotientRank

/-!
# Quotient rank in the diagonal Smith model

For a diagonal matrix with entries dividing a nonzero polynomial `d`, the
quotient-rank formula of Claim 3.9 is expressed using the determinantal
divisor `maxMinorGcd` of the whole diagonal matrix.
-/

namespace Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.SaturationDegree

open Matrix Polynomial

/-- Claim 3.9 in the diagonal Smith model. -/
theorem quotientRankFormula_diagonal {K : Type*} [Field K] [DecidableEq K] {g : ℕ}
    (s : Fin g → Polynomial K) {d : Polynomial K} (hd : d ≠ 0)
    (hs : ∀ i, s i ∣ d) :
    Module.finrank K
      (LinearMap.piMap (fun i : Fin g =>
        LinearMap.mulLeft K (AdjoinRoot.mk d (s i)))).range =
      g * d.natDegree - (maxMinorGcd g (Matrix.diagonal s)).natDegree := by
  classical
  have hprod : (∏ i : Fin g, s i) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _ hsi
    apply hd
    have hdvd := hs i
    rw [hsi] at hdvd
    exact zero_dvd_iff.mp hdvd
  have h := finrank_diagonal_range_mod (K := K) (d := d) hd s hs
  have hdeg : (∏ i : Fin g, s i).natDegree =
      (maxMinorGcd g (Matrix.diagonal s)).natDegree :=
    (natDegree_eq_of_associated (maxMinorGcd_diagonal_associated s)).symm
  simpa [hdeg, Fintype.card_fin] using h

end Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.SaturationDegree
