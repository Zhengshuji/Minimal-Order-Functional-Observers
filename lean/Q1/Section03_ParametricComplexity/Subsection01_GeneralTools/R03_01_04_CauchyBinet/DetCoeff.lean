import Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.R03_01_04_CauchyBinet.Interface
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

open Matrix Polynomial
open scoped BigOperators

namespace Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.CauchyBinet

open Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.CauchyBinet.GramKernel

/-- Reindexing between `Finset.powersetCard` and `Set.powersetCard`. -/
noncomputable def powersetCardEquiv (m j : ℕ) :
    ↥((Finset.univ : Finset (Fin m)).powersetCard j) ≃ Set.powersetCard (Fin m) j where
  toFun S := ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
  invFun S := ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S.1, S.2⟩⟩
  left_inv S := by
    apply Subtype.ext
    rfl
  right_inv S := by
    apply Subtype.ext
    rfl

/-- A principal minor summed over `Set.powersetCard` equals the `Finset.powersetCard`
enumeration used by Mathlib's characteristic-polynomial coefficient theorem. -/
theorem sum_principalMinors_set_eq_finset {ℓ ω : ℕ} (A : Matrix (Fin ℓ) (Fin ℓ) ℝ) :
    (∑ J : Set.powersetCard (Fin ℓ) ω,
        (A.submatrix (colEmb J) (colEmb J)).det) =
      ∑ s ∈ (Finset.univ : Finset (Fin ℓ)).powersetCard ω,
        (A.submatrix (Subtype.val : s → Fin ℓ) (Subtype.val : s → Fin ℓ)).det := by
  classical
  let e : ↥((Finset.univ : Finset (Fin ℓ)).powersetCard ω) ≃
      Set.powersetCard (Fin ℓ) ω := powersetCardEquiv ℓ ω
  have hdet : ∀ J : Set.powersetCard (Fin ℓ) ω,
      (A.submatrix (Subtype.val : J.1 → Fin ℓ) (Subtype.val : J.1 → Fin ℓ)).det =
        (A.submatrix (colEmb J) (colEmb J)).det := by
    intro J
    let σ : Fin ω ≃ J.1 :=
      (J.1.orderIsoOfFin (Set.powersetCard.card_eq J)).toEquiv
    have hsub : (A.submatrix (Subtype.val : J.1 → Fin ℓ) (Subtype.val : J.1 → Fin ℓ)).submatrix σ σ =
        A.submatrix (colEmb J) (colEmb J) := by
      ext i j
      simp [σ, colEmb, Finset.coe_orderIsoOfFin_apply]
    have h := Matrix.det_submatrix_equiv_self σ
      (A.submatrix (Subtype.val : J.1 → Fin ℓ) (Subtype.val : J.1 → Fin ℓ))
    rw [hsub] at h
    exact h.symm
  calc
    (∑ J : Set.powersetCard (Fin ℓ) ω,
        (A.submatrix (colEmb J) (colEmb J)).det)
      = ∑ J : Set.powersetCard (Fin ℓ) ω,
          (A.submatrix (Subtype.val : J.1 → Fin ℓ) (Subtype.val : J.1 → Fin ℓ)).det := by
        exact Finset.sum_congr rfl fun J _ => (hdet J).symm
    _ = ∑ s : ↥((Finset.univ : Finset (Fin ℓ)).powersetCard ω),
          (A.submatrix (Subtype.val : s.1 → Fin ℓ) (Subtype.val : s.1 → Fin ℓ)).det := by
        rw [← Fintype.sum_equiv e]
        intro s
        rfl
    _ = ∑ s ∈ (Finset.univ : Finset (Fin ℓ)).powersetCard ω,
          (A.submatrix (Subtype.val : s → Fin ℓ) (Subtype.val : s → Fin ℓ)).det := by
        let f : Finset (Fin ℓ) → ℝ := fun t =>
          (A.submatrix (Subtype.val : t → Fin ℓ) (Subtype.val : t → Fin ℓ)).det
        simpa [f] using Finset.sum_coe_sort
          (s := (Finset.univ : Finset (Fin ℓ)).powersetCard ω) f

/-- Evaluated Gram-kernel entries are principal minors of `M(λ)ᵀ M(μ)`. -/
theorem gramKernelEval_eq_principalMinor {q ℓ : ℕ} (ω : ℕ)
    (M : Matrix (Fin q) (Fin ℓ) ℝ[X]) (lam mu : ℝ)
    (J : Set.powersetCard (Fin ℓ) ω) :
    (((selectedCols M J).map (Polynomial.eval lam))ᵀ *
        ((selectedCols M J).map (Polynomial.eval mu))).det =
      ((((M.map (Polynomial.eval lam))ᵀ * (M.map (Polynomial.eval mu))).submatrix
        (colEmb J) (colEmb J))).det := by
  congr 1

/-- The Gram kernel is the `ω`-th coefficient of `det (1 + z M(λ)ᵀ M(μ))`. -/
theorem gramKernel_eq_det_coeff {q ℓ : ℕ} (ω : ℕ)
    (M : Matrix (Fin q) (Fin ℓ) ℝ[X]) (lam mu : ℝ) :
    GramKernel ω M lam mu =
      (Matrix.det (1 + (Polynomial.X : ℝ[X]) •
        (((M.map (Polynomial.eval lam))ᵀ * (M.map (Polynomial.eval mu))).map Polynomial.C))).coeff ω := by
  classical
  let A : Matrix (Fin ℓ) (Fin ℓ) ℝ :=
    (M.map (Polynomial.eval lam))ᵀ * (M.map (Polynomial.eval mu))
  have hK : GramKernel ω M lam mu =
      ∑ J : Set.powersetCard (Fin ℓ) ω,
        (A.submatrix (colEmb J) (colEmb J)).det := by
    rw [GramKernel]
    unfold Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.CauchyBinet.GramKernel.gramKernelEval
    exact Finset.sum_congr rfl fun J _ => gramKernelEval_eq_principalMinor ω M lam mu J
  calc
    GramKernel ω M lam mu
      = ∑ J : Set.powersetCard (Fin ℓ) ω,
          (A.submatrix (colEmb J) (colEmb J)).det := hK
    _ = ∑ s ∈ (Finset.univ : Finset (Fin ℓ)).powersetCard ω,
          (A.submatrix (Subtype.val : s → Fin ℓ) (Subtype.val : s → Fin ℓ)).det :=
        sum_principalMinors_set_eq_finset A
    _ = (Matrix.det (1 + (Polynomial.X : ℝ[X]) •
        (((M.map (Polynomial.eval lam))ᵀ * (M.map (Polynomial.eval mu))).map Polynomial.C))).coeff ω := by
        simpa [A] using (Matrix.coeff_det_one_add_X_smul_eq_sum_minors A ω).symm
  rfl

end Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.CauchyBinet
