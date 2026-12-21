import Mathlib

/-!
# Pinned DEC, interface 1: the two-sided lifting dimension interval

Abstract linear-algebra core of the "row-full-rank lifting" step of the pinned DEC proof
(`workspace/kronecker/PINNED_ORIGINAL_DEC.md`, section "固定阶筛选").

Data: a finite-dimensional vector space `V` and subspaces `A ≤ C`, `B ≤ C`
(in the application `A = row L₀`, `B = ker ρ`, `C = ρ⁻¹(W)` for the restriction
`ρ : V → T`).  A row space `X` with `A ≤ X ≤ C` and `X ⊔ B = C` is exactly a lift of the
compressed space `W = image of X`; its dimension is the number of independent original
rows.

The theorem: such a lift of dimension `q` exists iff
`dim (A ⊓ B) + dim C ≤ q + dim B` and `q ≤ dim C`.
For the compressed instance, rank–nullity yields the sum form
`r₀ + (dim W - s₀) ≤ q ≤ dim W + κ` when the prescribed rows are independent.
-/

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

namespace Q1.Section04_KroneckerDynamicProgramming.Subsection05_NonRowSlotOrder.OrderSpectrum

/-- Dimension of a supremum of disjoint subspaces. -/
lemma finrank_sup_of_inf_bot [FiniteDimensional K V] {P Q : Submodule K V}
    (h : P ⊓ Q = ⊥) : finrank K ↥(P ⊔ Q) = finrank K ↥P + finrank K ↥Q := by
  have h1 : finrank K ↥(P ⊔ Q) + finrank K ↥(P ⊓ Q) = finrank K ↥P + finrank K ↥Q :=
    Submodule.finrank_sup_add_finrank_inf_eq P Q
  rw [h] at h1
  simpa using h1

/-- Every dimension between `dim P` and `dim B` is attained by a subspace between `P` and `B`. -/
lemma exists_between [FiniteDimensional K V] (P B : Submodule K V) (hPB : P ≤ B) (d : ℕ)
    (h1 : finrank K ↥P ≤ d) (h2 : d ≤ finrank K ↥B) :
    ∃ Z : Submodule K V, P ≤ Z ∧ Z ≤ B ∧ finrank K ↥Z = d := by
  suffices H : ∀ n : ℕ, ∀ (P : Submodule K V) (d : ℕ), P ≤ B → d - finrank K ↥P = n →
      finrank K ↥P ≤ d → d ≤ finrank K ↥B →
      ∃ Z : Submodule K V, P ≤ Z ∧ Z ≤ B ∧ finrank K ↥Z = d from
    H _ P d hPB rfl h1 h2
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro P d hPB hEq h1 h2
      by_cases hd : d = finrank K ↥P
      · exact ⟨P, le_rfl, hPB, hd.symm⟩
      · have hlt : P < B := by
          rcases lt_or_eq_of_le hPB with h | h
          · exact h
          · exfalso
            rw [← h] at h2
            exact hd (le_antisymm h2 h1)
        have hnot : ¬ B ≤ P := hlt.2
        obtain ⟨v, hvB, hvP⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
        have hv0 : v ≠ 0 := by
          intro h; exact hvP (h ▸ P.zero_mem)
        let P' : Submodule K V := P ⊔ K ∙ v
        have hdisj : P ⊓ (K ∙ v) = ⊥ := by
          apply le_antisymm _ bot_le
          rintro x ⟨hxP, hxv⟩
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hxv
          by_cases hc0 : c = 0
          · have hx0 : x = 0 := by rw [← hc, hc0, zero_smul]
            simpa using hx0
          · exfalso
            apply hvP
            have hv_eq : v = c⁻¹ • x := by
              rw [← hc]
              simp [hc0]
            rw [hv_eq]
            exact P.smul_mem _ hxP
        have hP'le : P' ≤ B := by
          refine sup_le hPB ?_
          rw [Submodule.span_singleton_le_iff_mem]
          exact hvB
        have hspan1 : finrank K ↥(K ∙ v) = 1 := finrank_span_singleton hv0
        have hdim : finrank K ↥P' = finrank K ↥P + 1 := by
          have hsup := finrank_sup_of_inf_bot (K := K) (P := P) (Q := K ∙ v) hdisj
          rw [show P' = P ⊔ K ∙ v from rfl, hsup, hspan1]
        have h1' : finrank K ↥P' ≤ d := by omega
        have hltn : d - finrank K ↥P' < n := by omega
        obtain ⟨Z, hZ1, hZ2, hZ3⟩ := ih (d - finrank K ↥P') hltn P' d hP'le rfl h1' h2
        exact ⟨Z, le_trans le_sup_left hZ1, hZ2, hZ3⟩

/-- **Interface 1: the two-sided lifting dimension interval.**

A row space `X` with `A ≤ X ≤ C` and `X ⊔ B = C` is a lift of `C/B` containing `A`;
`finrank X` is the number of independent original rows. -/
theorem pinned_lift_iff [FiniteDimensional K V]
    (A B C : Submodule K V) (hAB : A ≤ C) (hBC : B ≤ C) (q : ℕ) :
    (∃ X : Submodule K V, A ≤ X ∧ X ≤ C ∧ X ⊔ B = C ∧ finrank K ↥X = q) ↔
      finrank K ↥(A ⊓ B) + finrank K ↥C ≤ q + finrank K ↥B ∧ q ≤ finrank K ↥C := by
  constructor
  · rintro ⟨X, hAX, hXC, hXB, hq⟩
    have hmod : finrank K ↥(X ⊔ B) + finrank K ↥(X ⊓ B) = finrank K ↥X + finrank K ↥B :=
      Submodule.finrank_sup_add_finrank_inf_eq X B
    rw [hXB, hq] at hmod
    have hle : finrank K ↥(A ⊓ B) ≤ finrank K ↥(X ⊓ B) :=
      Submodule.finrank_mono (inf_le_inf hAX le_rfl)
    have hqC : q ≤ finrank K ↥C := by
      rw [← hq]
      exact Submodule.finrank_mono hXC
    constructor
    · omega
    · exact hqC
  · rintro ⟨hlo, hhi⟩
    -- `A'`: a complement of `A ⊓ B` inside `A`.
    obtain ⟨E0, hE0⟩ := Submodule.exists_isCompl (A ⊓ B)
    let A' : Submodule K V := A ⊓ E0
    have hA'le : A' ≤ A := inf_le_left
    have hA'B : A' ⊓ B = ⊥ := by
      apply le_antisymm _ bot_le
      rintro x ⟨⟨hxA, hxE⟩, hxB⟩
      have hmem : x ∈ (A ⊓ B) ⊓ E0 := ⟨⟨hxA, hxB⟩, hxE⟩
      rw [hE0.inf_eq_bot] at hmem
      simpa using hmem
    have hAsup : (A ⊓ B) ⊔ A' = A := by
      have hmod := inf_sup_assoc_of_le (x := A) (y := E0) (z := A ⊓ B) inf_le_left
      rw [show E0 ⊔ (A ⊓ B) = ⊤ from by
            rw [sup_comm]; exact hE0.sup_eq_top, inf_top_eq] at hmod
      rw [sup_comm] at hmod
      simpa [A'] using hmod
    -- `D0`: a complement of `B` containing `A'`.
    obtain ⟨F, hF⟩ := Submodule.exists_isCompl (B ⊔ A')
    let D0 : Submodule K V := A' ⊔ F
    have hD0sup : B ⊔ D0 = ⊤ := by
      change B ⊔ (A' ⊔ F) = ⊤
      rw [← sup_assoc, hF.sup_eq_top]
    have hD0inf : B ⊓ D0 = ⊥ := by
      apply le_antisymm _ bot_le
      rintro x ⟨hxB, hxD⟩
      obtain ⟨a, haA', f, hfF, hsum⟩ := Submodule.mem_sup.mp hxD
      have hxB' : a + f ∈ B := hsum ▸ hxB
      have hfP : f ∈ B ⊔ A' := by
        have hf_eq : f = (a + f) - a := by abel
        rw [hf_eq]
        exact Submodule.sub_mem _ (Submodule.mem_sup_left hxB') (Submodule.mem_sup_right haA')
      have hfbot : f ∈ (⊥ : Submodule K V) := by
        rw [← hF.inf_eq_bot]
        exact ⟨hfP, hfF⟩
      have hf0 : f = 0 := by simpa using hfbot
      have haB : a ∈ B := by
        have hab : a + f ∈ B := hxB'
        simpa [hf0] using hab
      have habot : a ∈ (⊥ : Submodule K V) := by
        rw [← hA'B]
        exact ⟨haA', haB⟩
      have ha0 : a = 0 := by simpa using habot
      have hx0 : a + f = 0 := by rw [ha0, hf0, add_zero]
      rw [← hsum]
      simpa using hx0
    -- `D = C ⊓ D0`: a complement of `B` inside `C` containing `A'`.
    let D : Submodule K V := C ⊓ D0
    have hDsup : B ⊔ D = C := by
      have hmod := inf_sup_assoc_of_le (x := C) (y := D0) (z := B) hBC
      rw [sup_comm D0 B] at hmod
      rw [hD0sup, inf_top_eq] at hmod
      rw [sup_comm] at hmod
      simpa [D] using hmod
    have hDinf : B ⊓ D = ⊥ := by
      rw [← inf_assoc, inf_eq_left.mpr hBC, hD0inf]
    have hDfin : finrank K ↥D = finrank K ↥C - finrank K ↥B := by
      have h1 : finrank K ↥(B ⊔ D) + finrank K ↥(B ⊓ D) = finrank K ↥B + finrank K ↥D :=
        Submodule.finrank_sup_add_finrank_inf_eq B D
      rw [hDsup, hDinf, finrank_bot, add_zero] at h1
      omega
    -- `Z`: the kernel part with the prescribed dimension.
    have hBC' : finrank K ↥B ≤ finrank K ↥C := Submodule.finrank_mono hBC
    obtain ⟨Z, hZAB, hZB, hZdim⟩ :=
      exists_between (A ⊓ B) B inf_le_right (q + finrank K ↥B - finrank K ↥C)
        (by omega) (by omega)
    refine ⟨Z ⊔ D, ?_, ?_, ?_, ?_⟩
    · -- `A ≤ Z ⊔ D`
      rw [← hAsup]
      refine sup_le ?_ ?_
      · exact le_trans hZAB le_sup_left
      · exact le_trans (le_inf (le_trans hA'le hAB) (show A' ≤ D0 from le_sup_left)) le_sup_right
    · -- `Z ⊔ D ≤ C`
      exact sup_le (le_trans hZB hBC) inf_le_left
    · -- `(Z ⊔ D) ⊔ B = C`
      rw [sup_assoc, show D ⊔ B = C from by rw [sup_comm]; exact hDsup]
      exact sup_eq_right.mpr (le_trans hZB hBC)
    · -- `finrank (Z ⊔ D) = q`
      have hdisj : Z ⊓ D = ⊥ := by
        apply le_antisymm _ bot_le
        rintro x ⟨hxZ, hxD⟩
        have hmem : x ∈ B ⊓ D := ⟨hZB hxZ, hxD⟩
        rw [hDinf] at hmem
        simpa using hmem
      have hsup := finrank_sup_of_inf_bot (K := K) (P := Z) (Q := D) hdisj
      rw [hsup, hZdim, hDfin]
      omega

end Q1.Section04_KroneckerDynamicProgramming.Subsection05_NonRowSlotOrder.OrderSpectrum
