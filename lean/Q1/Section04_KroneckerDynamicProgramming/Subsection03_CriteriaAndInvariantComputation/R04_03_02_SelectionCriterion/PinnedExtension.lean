import Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.R04_03_02_SelectionCriterion.SelectionDefinitions

/-!
# Extending an independent family from a tight set

This is the fixed-subspace-family core of 04.03.02 Claim 3.9: under Hall's
condition, an independent family on a tight set can be extended to an
independent representative family on all labels.  The geometric passage from
a general-point family to a pointwise family is still outside this file.
-/

namespace Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.SelectionCriterion

open Module

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Fintype ι] [DecidableEq ι]

/-- Extend an independent family on a tight set to all labels. -/
theorem extendFromTight (E : ι → Submodule K V)
    (hHall : ∀ J : Finset ι, J.card ≤ finrank K ↥(J.sup E))
    {S : Finset ι} (hS : finrank K ↥(S.sup E) = S.card)
    {v : (i : {i : ι // i ∈ S}) → V}
    (hv_mem : ∀ i, v i ∈ E i.val) (hv_ind : LinearIndependent K v) :
    ∃ w : ι → V, (∀ i, w i ∈ E i) ∧ LinearIndependent K w ∧
      ∀ i (hi : i ∈ S), w i = v ⟨i, hi⟩ := by
  classical
  let C := {i : ι // i ∉ S}
  let Q : Submodule K V := S.sup E
  let q : V →ₗ[K] V ⧸ Q := Submodule.mkQ Q
  let E' : C → Submodule K (V ⧸ Q) := fun i => (E i.val).map q
  have hHallC : ∀ J : Finset C, J.card ≤ finrank K ↥(J.sup E') := by
    intro J
    have hJcard : (J.image Subtype.val).card = J.card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    have hdisj : Disjoint S (J.image Subtype.val) := by
      rw [Finset.disjoint_left]
      intro a haS haJ
      simp only [Finset.mem_image] at haJ
      obtain ⟨c, -, hc⟩ := haJ
      exact (hc ▸ c.2) haS
    have h := hall_quotient_of_tight E hHall hS hdisj (J := J.image Subtype.val)
    rw [hJcard] at h
    have hsup : ((J.image Subtype.val).sup E).map q = J.sup E' := by
      rw [Finset.sup_image]
      exact map_finset_sup q (fun i => E i.val) J
    rwa [hsup] at h
  obtain ⟨w, hw_mem, hw_ind⟩ := rado E' hHallC
  have hchoice : ∀ i : C, ∃ e ∈ E i.val, q e = w i := fun i =>
    Submodule.mem_map.mp (hw_mem i)
  choose e he_mem he_q using hchoice
  have huq : ∀ s : {i : ι // i ∈ S}, q (v s) = 0 := by
    intro s
    change (Submodule.mkQ Q) (v s) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Finset.le_sup (f := E) s.2 (hv_mem s)
  have hf : LinearIndependent K
      (fun o : {i : ι // i ∈ S} ⊕ C => Sum.elim v e o) :=
    linearIndependent_sum_of_quotient (q := q) (u := v) hv_ind huq
      (w := w) hw_ind (v' := e) he_q
  let τ : {i : ι // i ∈ S} ⊕ C ≃ ι := Equiv.sumCompl (fun i => i ∈ S)
  let w' : ι → V := fun i => Sum.elim v e (τ.symm i)
  refine ⟨w', ?_, ?_, ?_⟩
  · intro i
    cases hτ : τ.symm i with
    | inl s =>
        have hi : i = s.val := by
          have h := Equiv.apply_symm_apply τ i
          rw [hτ] at h
          rw [Equiv.sumCompl_apply_inl] at h
          exact h.symm
        subst hi
        simpa [w', hτ] using hv_mem s
    | inr c =>
        have hi : i = c.val := by
          have h := Equiv.apply_symm_apply τ i
          rw [hτ] at h
          rw [Equiv.sumCompl_apply_inr] at h
          exact h.symm
        subst hi
        simpa [w', hτ] using he_mem c
  · have h := hf.comp τ.symm τ.symm.injective
    simpa [w', Function.comp_def] using h
  · intro i hi
    have hτ : τ.symm i = Sum.inl ⟨i, hi⟩ := by
      exact Equiv.sumCompl_symm_apply_of_pos (p := fun i => i ∈ S) hi
    simp [w', hτ]

/-- Claim 3.9 for a maximal tight set in the fixed-subspace-family model. -/
theorem extendFromMaxTight (E : ι → Submodule K V)
    (hHall : ∀ J : Finset ι, J.card ≤ finrank K ↥(J.sup E))
    {B : Finset ι} (hB : MaxTight E B)
    {v : (i : {i : ι // i ∈ B}) → V}
    (hv_mem : ∀ i, v i ∈ E i.val) (hv_ind : LinearIndependent K v) :
    ∃ w : ι → V, (∀ i, w i ∈ E i) ∧ LinearIndependent K w ∧
      ∀ i (hi : i ∈ B), w i = v ⟨i, hi⟩ := by
  have htight : finrank K ↥(B.sup E) = B.card := hB.1
  exact extendFromTight E hHall htight hv_mem hv_ind

end Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.SelectionCriterion
