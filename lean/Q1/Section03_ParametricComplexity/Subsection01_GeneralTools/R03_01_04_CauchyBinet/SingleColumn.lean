import Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.R03_01_04_CauchyBinet.Interface

open Matrix Polynomial
open scoped BigOperators

namespace Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.CauchyBinet

open Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.CauchyBinet.GramKernel

/-- Cauchy--Binet for one fixed column set `J`. -/
theorem singleColumn_CauchyBinet {q ℓ : ℕ} (ω : ℕ)
    (M : Matrix (Fin q) (Fin ℓ) ℝ[X]) (lam mu : ℝ)
    (J : Set.powersetCard (Fin ℓ) ω) :
    (((selectedCols M J).map (Polynomial.eval lam))ᵀ *
        ((selectedCols M J).map (Polynomial.eval mu))).det =
      ∑ I : Set.powersetCard (Fin q) ω,
        (maximalMinor M (rowEmb I) (colEmb J)).eval lam *
          (maximalMinor M (rowEmb I) (colEmb J)).eval mu := by
  rw [Matrix.det_mul_eq_sum_det_submatrix]
  refine Finset.sum_congr rfl fun I _ => ?_
  congr 1
  · rw [← Matrix.transpose_submatrix, Matrix.det_transpose, Matrix.submatrix_map,
      eval_maximalMinor, selectedCols_apply, Matrix.submatrix_submatrix, Matrix.submatrix_map]
    rfl
  · rw [Matrix.submatrix_map, eval_maximalMinor, selectedCols_apply,
      Matrix.submatrix_submatrix, Matrix.submatrix_map]
    rfl

end Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.CauchyBinet
