import Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.R04_03_01_AllowedSections.Main
import Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.R04_03_03_PrefixCriterion.Main
import Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.R04_03_04_SaturationDegree.PolynomialRankProfile
import Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.R04_03_04_SaturationDegree.PinnedSectionsFrame

namespace Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.SaturationDegree

open Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.AllowedSections
open Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.PrefixCriterion

variable {F : Type} [Field F] {rows : ℕ}

/-- A frame for the pinned space gives a finite exact capacity profile
for that space. The generic rank is attained, and all finite tests come
from the rank-drop set of the very same frame. -/
theorem exists_pinned_capacity_profile (a : Fin rows → ℕ)
    (P : Submodule F (Fin rows → Polynomial F)) (e : ℕ) :
    ∃ cols : ℕ, ∃ M : Matrix (Fin rows) (Fin cols) (Polynomial F),
      ∃ g : ℕ, ∃ E : Finset F,
        (∃ x : F, (rightBlockSectionEval a e M (some x)).rank = g) ∧
        (∀ x : F, (rightBlockSectionEval a e M (some x)).rank ≤ g) ∧
        (∀ x : Option F, Submodule.span F (Set.range (rightBlockSectionEval a e M x).col) =
          (pinnedSectionSpace a P e).map (pinnedEvaluation a e x)) ∧
        ∀ j : ℕ,
          j ≤ pointwiseCapacity (fun x e' => (pinnedSectionSpace a P e').map
            (pinnedEvaluation a e' x)) e ↔
          j ≤ (rightBlockSectionEval a e M none).rank ∧ j ≤ g ∧
             ∀ x ∈ E, j ≤ (rightBlockSectionEval a e M (some x)).rank := by
  obtain ⟨cols, M, _, _, hM⟩ := exists_pinned_section_frame a P e
  obtain ⟨g, E, hg, hmax, htest⟩ := exists_section_capacity_profile a (fun _ => M) e
  let V := fun x f => (pinnedSectionSpace a P f).map (pinnedEvaluation a f x)
  let W := fun x f => Submodule.span F (Set.range (rightBlockSectionEval a f M x).col)
  have hc : pointwiseCapacity V e = pointwiseCapacity W e := by
    apply le_antisymm
    · obtain ⟨x, hx⟩ := (pointwiseCapacity_spec W e).1
      have ht := (pointwiseCapacity_spec V e).2 x
      rw [← show W x e = V x e from hM x, hx] at ht
      exact ht
    · obtain ⟨x, hx⟩ := (pointwiseCapacity_spec V e).1
      have ht := (pointwiseCapacity_spec W e).2 x
      rw [show W x e = V x e from hM x, hx] at ht
      exact ht
  refine ⟨cols, M, g, E, hg, hmax, hM, fun j => ?_⟩
  change j ≤ pointwiseCapacity V e ↔ _
  rw [hc]
  exact htest j

end Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.SaturationDegree
