import Q1.Section02_FeasibilityCertificates.Subsection02_SpectralForms.R02_02_03_GramKernel.Auxiliary


/-!
`Q1/Section02_FeasibilityCertificates/Subsection02_SpectralForms/R02_02_03_GramKernel/Kernel.lean`

02.02.03 Proposition 3（Gram 核的 Cauchy–Binet 形式）：
`K(λ,μ) = ∑_{I,J} f_{I,J}(λ) f_{I,J}(μ)`。
-/

open Matrix Polynomial
open scoped BigOperators

set_option linter.style.haveILetI false

namespace Q1.Section02_FeasibilityCertificates.Subsection02_SpectralForms.GramKernel

variable {K : Type*} [Field K]

/-- Gram 核在 `λ, μ` 处的值：对每个 `ω` 元列集 `J`，取
`det (P(λ)_{:,J}ᵀ P(μ)_{:,J})` 再求和。 -/
noncomputable def gramKernelEval {q ℓ : ℕ} (ω : ℕ) (P : Matrix (Fin q) (Fin ℓ) K[X])
    (lam mu : K) : K :=
  ∑ J : Set.powersetCard (Fin ℓ) ω,
    (((selectedCols P J).map (Polynomial.eval lam))ᵀ *
      ((selectedCols P J).map (Polynomial.eval mu))).det

/-- **Proposition 4**：Gram 核等于全部极大子式的双重和。 -/
theorem gramKernelEval_eq_double_sum {q ℓ : ℕ} (ω : ℕ) (P : Matrix (Fin q) (Fin ℓ) K[X])
    (lam mu : K) :
    gramKernelEval ω P lam mu =
      ∑ I : Set.powersetCard (Fin q) ω, ∑ J : Set.powersetCard (Fin ℓ) ω,
        (maximalMinor P (rowEmb I) (colEmb J)).eval lam *
          (maximalMinor P (rowEmb I) (colEmb J)).eval mu := by
  classical
  have hterm : ∀ J : Set.powersetCard (Fin ℓ) ω,
      (((selectedCols P J).map (Polynomial.eval lam))ᵀ *
        ((selectedCols P J).map (Polynomial.eval mu))).det
        = ∑ I : Set.powersetCard (Fin q) ω,
            (maximalMinor P (rowEmb I) (colEmb J)).eval lam *
              (maximalMinor P (rowEmb I) (colEmb J)).eval mu := by
    intro J
    rw [Matrix.det_mul_eq_sum_det_submatrix]
    refine Finset.sum_congr rfl fun I _ => ?_
    congr 1
    · rw [← Matrix.transpose_submatrix, Matrix.det_transpose, Matrix.submatrix_map,
        eval_maximalMinor, selectedCols_apply, Matrix.submatrix_submatrix, Matrix.submatrix_map]
      rfl
    · rw [Matrix.submatrix_map, eval_maximalMinor, selectedCols_apply,
        Matrix.submatrix_submatrix, Matrix.submatrix_map]
      rfl
  calc gramKernelEval ω P lam mu
      = ∑ J : Set.powersetCard (Fin ℓ) ω,
          ∑ I : Set.powersetCard (Fin q) ω,
            (maximalMinor P (rowEmb I) (colEmb J)).eval lam *
              (maximalMinor P (rowEmb I) (colEmb J)).eval mu := by
        unfold gramKernelEval
        exact Finset.sum_congr rfl fun J _ => hterm J
    _ = ∑ I : Set.powersetCard (Fin q) ω,
          ∑ J : Set.powersetCard (Fin ℓ) ω,
            (maximalMinor P (rowEmb I) (colEmb J)).eval lam *
              (maximalMinor P (rowEmb I) (colEmb J)).eval mu :=
        Finset.sum_comm

/-- `ω` 超过列数时 Gram 核为零。 -/
theorem gramKernelEval_eq_zero_of_lt {q ℓ : ℕ} (ω : ℕ) (P : Matrix (Fin q) (Fin ℓ) K[X])
    (lam mu : K) (h : ℓ < ω) : gramKernelEval ω P lam mu = 0 := by
  classical
  haveI : IsEmpty (Set.powersetCard (Fin ℓ) ω) :=
    ⟨fun J => by
      have h1 : (J : Finset (Fin ℓ)).card ≤ ℓ := by
        simpa using Finset.card_le_univ (J : Finset (Fin ℓ))
      have h2 : (J : Finset (Fin ℓ)).card = ω := Set.powersetCard.card_eq J
      omega⟩
  simp [gramKernelEval]

end Q1.Section02_FeasibilityCertificates.Subsection02_SpectralForms.GramKernel
