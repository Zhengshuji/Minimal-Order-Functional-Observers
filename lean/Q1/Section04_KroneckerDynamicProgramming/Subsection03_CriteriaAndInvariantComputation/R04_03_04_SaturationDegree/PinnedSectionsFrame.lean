import Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.R04_03_01_AllowedSections.Main
import Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.R04_03_04_SaturationDegree.PolynomialRankProfile

namespace Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.SaturationDegree

open Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.AllowedSections

variable {F : Type} [Field F] {rows : ℕ}

/-- Construct a finite frame of all pinned sections and identify its
evaluation column spans with the evaluated allowed spaces. -/
theorem exists_pinned_section_frame (a : Fin rows → ℕ)
    (P : Submodule F (Fin rows → Polynomial F)) (e : ℕ) :
    ∃ cols : ℕ, ∃ M : Matrix (Fin rows) (Fin cols) (Polynomial F),
      (∀ i j, (M i j).natDegree ≤ a i - e) ∧
      (∀ i j, a i < e → M i j = 0) ∧
      ∀ x : Option F, Submodule.span F (Set.range (rightBlockSectionEval a e M x).col) =
        (pinnedSectionSpace a P e).map (pinnedEvaluation a e x) := by
  classical
  let U := pinnedSectionSpace a P e
  let _ : Module.Finite F U := pinnedSectionSpace_finite a P e
  let b := Module.finBasis F U
  let M := fun i j => (b j).val i
  have hspan : Submodule.span F (Set.range (Matrix.col M)) = U := by
    have h := congrArg (Submodule.map U.subtype) b.span_eq
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at h
    exact h
  refine ⟨_, M, fun i j => (b j).property.1 i, fun i j => (b j).property.2.1 i, fun x => ?_⟩
  have hcol : (rightBlockSectionEval a e M x).col = pinnedEvaluation a e x ∘ Matrix.col M := by
    funext j i
    cases x with
    | some x => rfl
    | none =>
      change (if e ≤ a i then (M i j).coeff (a i - e) else 0) =
        (if e ≤ a i then (Polynomial.lcoeff F (a i - e)).comp (LinearMap.proj i)
          else (0 : (Fin rows → Polynomial F) →ₗ[F] F)) (Matrix.col M j)
      by_cases hi : e ≤ a i <;> simp only [hi, ite_true, ite_false] <;> rfl
  rw [hcol, Set.range_comp, ← Submodule.map_span, hspan]

end Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.SaturationDegree
