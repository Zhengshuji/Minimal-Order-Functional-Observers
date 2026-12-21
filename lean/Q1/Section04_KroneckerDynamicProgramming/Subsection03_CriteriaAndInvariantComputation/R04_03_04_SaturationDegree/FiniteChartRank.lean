import Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.R03_01_01_MatrixPencilRank.Interface
import Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.R04_03_03_PrefixCriterion.Main

/-!
# Finite-chart generic rank

For a polynomial matrix `M`, the maximum rank of its affine specializations
`M(x)` equals its normal rank over `ℂ(t)`.  This is the finite-chart part of
04.03.04 Claim 3.4; the compatibility with the infinity chart is recorded
separately.
-/

namespace Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.SaturationDegree

open Matrix Polynomial

open Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.PrefixCriterion
open Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.MatrixPencilRank

/-- The affine-chart fibres of a polynomial matrix frame. -/
noncomputable def finiteChartFibers {rows cols : ℕ}
    (M : Matrix (Fin rows) (Fin cols) (Polynomial ℂ)) :
    ℂ → ℕ → Submodule ℂ (Fin rows → ℂ) :=
  fun x _ => Submodule.span ℂ (Set.range (M.map (Polynomial.eval x)).col)

/-- On the affine chart, the maximum fibre dimension is the normal rank. -/
theorem pointwiseMaxRank_finiteChart_eq_normalRank {rows cols : ℕ}
    (M : Matrix (Fin rows) (Fin cols) (Polynomial ℂ)) :
    pointwiseMaxRank (finiteChartFibers M) 0 =
      Q1.Tools.NormalRank.normalRank M := by
  classical
  let V := finiteChartFibers M
  have hspec := pointwiseMaxRank_spec V 0
  have hrank (x : ℂ) :
      Module.finrank ℂ (V x 0) = (M.map (Polynomial.eval x)).rank := by
    dsimp [V, finiteChartFibers]
    exact (Matrix.rank_eq_finrank_span_cols _).symm
  have hle : pointwiseMaxRank V 0 ≤ Q1.Tools.NormalRank.normalRank M := by
    obtain ⟨x, hx⟩ := hspec.1
    rw [hrank x] at hx
    rw [← hx]
    exact rank_eval_le_normalRank M x
  have hge : Q1.Tools.NormalRank.normalRank M ≤ pointwiseMaxRank V 0 := by
    obtain ⟨x, hx⟩ := exists_rank_eval_eq_normalRank M
    have hx' : (M.map (Polynomial.eval x)).rank = Q1.Tools.NormalRank.normalRank M := by
      simpa [pointRank] using hx
    have hxle := hspec.2 x
    rw [hrank x, hx'] at hxle
    exact hxle
  exact le_antisymm hle hge

end Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.SaturationDegree
