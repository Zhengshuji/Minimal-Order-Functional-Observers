import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace Q1.LinearAlgebra.BasisExtraction

open Submodule

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- **Basis extraction.**  A finite family spanning a space of dimension `ω`
contains `ω` linearly independent members. -/
theorem exists_injective_linearIndependent {ι : Type*} [Fintype ι] {ω : ℕ}
    (v : ι → V) (hω : Module.finrank K (Submodule.span K (Set.range v)) = ω) :
    ∃ κ : Fin ω → ι, Function.Injective κ ∧ LinearIndependent K (v ∘ κ) := by
  classical
  obtain ⟨s, hsind, hsmax⟩ := exists_maximal_linearIndepOn K v
  have himg : (v '' s) = Set.range (fun x : s => v x) := by
    ext y
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, x.2, rfl⟩
  have hspan : Submodule.span K (Set.range (fun x : s => v x)) =
      Submodule.span K (Set.range v) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨x, rfl⟩
      exact Submodule.subset_span ⟨x.1, rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      by_cases hi : i ∈ s
      · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
      · obtain ⟨a, ha, ha'⟩ := hsmax i hi
        rw [himg] at ha'
        have hv : v i = a⁻¹ • (a • v i) := by
          rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
        rw [hv]
        exact Submodule.smul_mem _ _ ha'
  have hcard : Fintype.card s = ω := by
    rw [← hω, ← hspan]
    exact (finrank_span_eq_card hsind.linearIndependent).symm
  let e : s ≃ Fin ω := Fintype.equivFinOfCardEq hcard
  refine ⟨fun j => (e.symm j).1, ?_, ?_⟩
  · intro j j' h
    have h' : e.symm j = e.symm j' := Subtype.ext h
    exact e.symm.injective h'
  · have h := hsind.linearIndependent.comp (fun j : Fin ω => e.symm j) e.symm.injective
    have hfun : (v ∘ (fun j : Fin ω => (e.symm j : s).1)) =
        ((fun x : s => v x) ∘ (fun j => e.symm j)) := rfl
    rw [hfun]
    exact h

end Q1.LinearAlgebra.BasisExtraction
