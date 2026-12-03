import Q1.Section02_FeasibilityCertificates.Subsection02_SpectralForms.R02_02_03_GramKernel.Kernel

/-!
`Q1/Section02_FeasibilityCertificates/Subsection02_SpectralForms/R02_02_03_GramKernel/RealSquare.lean`

01.01.09 推论 16(3) 的实参数版本：`K(α,α) = ∑ f_{I,J}(α)^2`，从而非负、
且为零当且仅当全部极大子式在 `α` 处消失（实系数情形）。
-/

open Matrix Polynomial
open scoped BigOperators

namespace Q1.Section02_FeasibilityCertificates.Subsection02_SpectralForms.GramKernel

/-- 实参数处的 Gram 核是极大子式值的平方和。 -/
theorem gramKernelEval_self_eq_sum_sq {q ℓ : ℕ} (ω : ℕ)
    (P : Matrix (Fin q) (Fin ℓ) ℝ[X]) (α : ℝ) :
    gramKernelEval ω P α α =
      ∑ I : Set.powersetCard (Fin q) ω, ∑ J : Set.powersetCard (Fin ℓ) ω,
        ((maximalMinor P (rowEmb I) (colEmb J)).eval α) ^ 2 := by
  rw [gramKernelEval_eq_double_sum]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  ring

/-- 实参数处：`K(α,α)=0` 当且仅当全部极大子式在 `α` 处为零。 -/
theorem gramKernelEval_self_eq_zero_iff {q ℓ : ℕ} (ω : ℕ)
    (P : Matrix (Fin q) (Fin ℓ) ℝ[X]) (α : ℝ) :
    gramKernelEval ω P α α = 0 ↔
      ∀ (I : Set.powersetCard (Fin q) ω) (J : Set.powersetCard (Fin ℓ) ω),
        (maximalMinor P (rowEmb I) (colEmb J)).eval α = 0 := by
  rw [gramKernelEval_self_eq_sum_sq]
  constructor
  · intro h I J
    have h1 : ∀ I ∈ Finset.univ,
        (∑ J : Set.powersetCard (Fin ℓ) ω,
          ((maximalMinor P (rowEmb I) (colEmb J)).eval α) ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun I _ => Finset.sum_nonneg (fun J _ => sq_nonneg _))).mp h
    have h2 := h1 I (Finset.mem_univ I)
    have h3 : ((maximalMinor P (rowEmb I) (colEmb J)).eval α) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun J _ => (sq_nonneg _ : 0 ≤ ((maximalMinor P (rowEmb I) (colEmb J)).eval α) ^ 2))).mp h2 J
        (Finset.mem_univ J)
    exact sq_eq_zero_iff.mp h3
  · rintro h
    refine Finset.sum_eq_zero fun I _ => Finset.sum_eq_zero fun J _ => ?_
    rw [h I J]
    ring


/-- 实系数多项式在共轭频率处的值等于原值的共轭。 -/
theorem eval_map_conj (p : ℝ[X]) (α : ℂ) :
    Polynomial.eval (star α) (p.map (algebraMap ℝ ℂ))
      = star (Polynomial.eval α (p.map (algebraMap ℝ ℂ))) := by
  rw [Polynomial.eval_map, Polynomial.eval_map]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [Polynomial.eval₂_add, hp, hq]
      rw [star_add]
  | monomial n a => simp

end Q1.Section02_FeasibilityCertificates.Subsection02_SpectralForms.GramKernel
