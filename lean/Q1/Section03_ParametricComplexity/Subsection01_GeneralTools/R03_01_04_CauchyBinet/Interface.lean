import Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.R03_01_04_CauchyBinet.GramKernelMain
import Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.R03_01_02_BezoutWindow.WindowMain

/-!
Current Section03.01.04 interface over the legacy L02.02.03 Gram-kernel formalization.
-/

open Matrix Polynomial
open scoped BigOperators

namespace Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.CauchyBinet

open Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.CauchyBinet.GramKernel
open Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.BezoutWindow.WindowMatrix

/-- The double-variable Gram kernel, using the legacy column-sum representation. -/
noncomputable def GramKernel {q ℓ : ℕ} (ω : ℕ)
    (M : Matrix (Fin q) (Fin ℓ) ℝ[X]) (lam mu : ℝ) : ℝ :=
  Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.CauchyBinet.GramKernel.gramKernelEval
    ω M lam mu

/-- The Gram kernel is the column-sum Cauchy--Binet form. -/
theorem gramKernelEval_eq_column_sum {q ℓ : ℕ} (ω : ℕ)
    (M : Matrix (Fin q) (Fin ℓ) ℝ[X]) (lam mu : ℝ) :
    GramKernel ω M lam mu =
      Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.CauchyBinet.GramKernel.gramKernelEval
        ω M lam mu := rfl

/-- The Gram kernel is the double sum over all maximal minors. -/
theorem gramKernelEval_eq_double_sum {q ℓ : ℕ} (ω : ℕ)
    (M : Matrix (Fin q) (Fin ℓ) ℝ[X]) (lam mu : ℝ) :
    GramKernel ω M lam mu =
      ∑ I : Set.powersetCard (Fin q) ω,
        ∑ J : Set.powersetCard (Fin ℓ) ω,
          (Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.CauchyBinet.GramKernel.maximalMinor
              M (Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.CauchyBinet.GramKernel.rowEmb I)
                (Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.CauchyBinet.GramKernel.colEmb J)).eval lam *
            (Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.CauchyBinet.GramKernel.maximalMinor
              M (Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.CauchyBinet.GramKernel.rowEmb I)
                (Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.CauchyBinet.GramKernel.colEmb J)).eval mu := by
  simpa [GramKernel] using
    (Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.CauchyBinet.GramKernel.gramKernelEval_eq_double_sum
      (K := ℝ) ω M lam mu)

/-- Window Gram matrix of all maximal minors. -/
noncomputable def windowGram {q ℓ : ℕ} (ω : ℕ)
    (M : Matrix (Fin q) (Fin ℓ) ℝ[X]) : Matrix (Fin (2 * ω)) (Fin (2 * ω)) ℝ :=
  (Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.BezoutWindow.WindowMatrix.windowMatrix
      (Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.CauchyBinet.GramKernel.windowMinorFamily M ω) ω)ᵀ *
    Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.BezoutWindow.WindowMatrix.windowMatrix
      (Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.CauchyBinet.GramKernel.windowMinorFamily M ω) ω

/-- Entry form of the window Gram matrix. -/
theorem windowGram_entry {q ℓ : ℕ} (ω : ℕ)
    (M : Matrix (Fin q) (Fin ℓ) ℝ[X]) (t t' : Fin (2 * ω)) :
    windowGram ω M t t' =
      ∑ j : Fin ω,
        if (j : ℕ) ≤ (t : ℕ) ∧ (j : ℕ) ≤ (t' : ℕ) then
          Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.CauchyBinet.GramKernel.coeffGram
            M ω ((t : ℕ) - (j : ℕ)) ((t' : ℕ) - (j : ℕ))
        else 0 := by
  simpa [windowGram] using
    (Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.CauchyBinet.GramKernel.windowGram_entry
      (K := ℝ) M ω t t')

/-- Factorization of the Gram kernel under right multiplication. -/
theorem gramKernel_factor {q ω k : ℕ}
    (Q : Matrix (Fin q) (Fin ω) ℝ[X]) (B : Matrix (Fin ω) (Fin k) ℝ)
    (lam mu : ℝ) :
    GramKernel ω (Q * B.map Polynomial.C) lam mu =
      (B * Bᵀ).det * GramKernel ω Q lam mu := by
  simpa [GramKernel] using
    (Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.CauchyBinet.GramKernel.gramKernel_factor
      (K := ℝ) Q B lam mu)

/-- Joint-coordinate specialization: right multiplication by `T * B_S`. -/
theorem gramKernel_joint_factor {q ω t k : ℕ}
    (Q : Matrix (Fin q) (Fin ω) ℝ[X])
    (T : Matrix (Fin ω) (Fin t) ℝ) (B_S : Matrix (Fin t) (Fin k) ℝ)
    (lam mu : ℝ) :
    GramKernel ω (Q * (T * B_S).map Polynomial.C) lam mu =
      ((T * B_S) * (T * B_S)ᵀ).det * GramKernel ω Q lam mu := by
  simpa using gramKernel_factor Q (T * B_S) lam mu

end Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.CauchyBinet
