import Mathlib
import Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.R04_03_02_SelectionCriterion.PinnedTightSets

/-!
# Rado’s theorem for subspaces

An independent choice of one vector in each member of a finite subspace
family exists exactly when every subfamily spans at least its cardinality.
The sufficiency proof uses induction, splitting at a proper tight set when
one exists and quotienting by a single representative otherwise.
-/

namespace Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.SelectionCriterion

open Module

variable {K V ι : Type*} [Field K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Fintype ι] [DecidableEq ι]

/-- **Necessity**: independent representatives force Hall's condition. -/
theorem hall_of_independent (E : ι → Submodule K V) (v : ι → V)
    (hv : ∀ i, v i ∈ E i) (hind : LinearIndependent K v) :
    ∀ J : Finset ι, J.card ≤ finrank K ↥(J.sup E) := by
  intro J
  let vJ : {i // i ∈ J} → V := fun i => v i
  have hindJ : LinearIndependent K vJ := by
    have h := hind.comp (fun i : {i // i ∈ J} => (i : ι)) Subtype.val_injective
    simpa [vJ, Function.comp_def] using h
  have hcard : Fintype.card {i // i ∈ J} = J.card := Fintype.card_coe J
  have hfincard : finrank K ↥(Submodule.span K (Set.range vJ)) = Fintype.card {i // i ∈ J} :=
    finrank_span_eq_card hindJ
  have hspan : Submodule.span K (Set.range vJ) ≤ J.sup E := by
    rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    exact Finset.le_sup (f := E) i.2 (hv i)
  calc J.card = finrank K ↥(Submodule.span K (Set.range vJ)) := by rw [hfincard, hcard]
    _ ≤ finrank K ↥(J.sup E) := Submodule.finrank_mono hspan

/-- In the "no proper tight set" case, every proper nonempty `J` is strictly
non-tight: `|J| + 1 ≤ dim ∑_{i ∈ J} E i`. -/
theorem strict_of_not_tight (E : ι → Submodule K V)
    (hHall : ∀ J : Finset ι, J.card ≤ finrank K ↥(J.sup E))
    (hno : ∀ S : Finset ι, S.Nonempty → S ≠ Finset.univ →
      finrank K ↥(S.sup E) ≠ S.card)
    {J : Finset ι} (hJne : J.Nonempty) (hJprop : J ≠ Finset.univ) :
    J.card + 1 ≤ finrank K ↥(J.sup E) := by
  have hge : J.card ≤ finrank K ↥(J.sup E) := hHall J
  have hne : finrank K ↥(J.sup E) ≠ J.card := hno J hJne hJprop
  omega

/-- Hall at the singleton `{i0}` gives a nonzero element of `E i0`. -/
theorem exists_nonzero (E : ι → Submodule K V)
    (hHall : ∀ J : Finset ι, J.card ≤ finrank K ↥(J.sup E)) (i0 : ι) :
    ∃ v ∈ E i0, v ≠ 0 := by
  by_contra h
  push Not at h
  have hbot : E i0 = ⊥ := by
    ext v
    constructor
    · intro hv
      exact h v hv
    · intro hv
      have hv0 : v = 0 := by simpa using hv
      rw [hv0]
      exact (E i0).zero_mem
  have h1 : 1 ≤ finrank K ↥(E i0) := by
    have := hHall {i0}
    simpa using this
  rw [hbot] at h1
  simp at h1

/-- Hall survives quotienting by `⟨v⟩` in the "no proper tight set" case:
for `J` avoiding `i0`, the image of `∑_{i ∈ J} E i` in `V / ⟨v⟩` has dimension
at least `|J|`. -/
theorem hall_quotient_of_no_tight (E : ι → Submodule K V)
    (hHall : ∀ J : Finset ι, J.card ≤ finrank K ↥(J.sup E))
    (hno : ∀ S : Finset ι, S.Nonempty → S ≠ Finset.univ →
      finrank K ↥(S.sup E) ≠ S.card)
    {i0 : ι} {v : V} (hv0 : v ≠ 0)
    {J : Finset ι} (hi0 : i0 ∉ J) :
    J.card ≤ finrank K ↥((J.sup E).map (Submodule.mkQ (Submodule.span K ({v} : Set V)))) := by
  let P : Submodule K V := J.sup E
  let Q : Submodule K V := Submodule.span K ({v} : Set V)
  let q : V →ₗ[K] V ⧸ Q := Submodule.mkQ Q
  change J.card ≤ finrank K ↥(P.map q)
  have hrank := LinearMap.finrank_range_add_finrank_ker (q.comp P.subtype)
  have hrange : LinearMap.range (q.comp P.subtype) = P.map q := by
    ext x
    constructor
    · rintro ⟨l, rfl⟩
      exact Submodule.mem_map.mpr ⟨l, l.2, rfl⟩
    · rintro ⟨l, hl, rfl⟩
      exact ⟨⟨l, hl⟩, rfl⟩
  have hker : LinearMap.ker (q.comp P.subtype) = (P ⊓ Q).comap P.subtype := by
    ext x
    constructor
    · intro hx
      refine ⟨x.2, ?_⟩
      have h0 : (q.comp P.subtype) x = 0 := LinearMap.mem_ker.mpr hx
      have h1 : q (x : V) = 0 := h0
      rw [← Submodule.ker_mkQ Q]
      exact LinearMap.mem_ker.mp h1
    · intro hx
      apply LinearMap.mem_ker.mpr
      have h0 : (x : V) ∈ Q := hx.2
      rw [← Submodule.ker_mkQ Q] at h0
      exact LinearMap.mem_ker.mp h0
  have hfin : finrank K ↥(LinearMap.ker (q.comp P.subtype)) = finrank K ↥(P ⊓ Q) := by
    rw [hker]
    exact (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq
  rw [hrange, hfin] at hrank
  by_cases hmem : v ∈ P
  · have hQle : Q ≤ P := by
      rw [show Q = Submodule.span K ({v} : Set V) from rfl,
        Submodule.span_singleton_le_iff_mem]
      exact hmem
    have hPQ : P ⊓ Q = Q := inf_eq_right.mpr hQle
    have hQdim : finrank K ↥Q = 1 := by
      have := finrank_span_singleton (K := K) hv0
      simpa [Q] using this
    have hJne : J.Nonempty := by
      by_contra hJ
      have hJ0 : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJ
      have hPbot : P = ⊥ := by
        show J.sup E = ⊥
        rw [hJ0]
        simp
      rw [hPbot] at hmem
      have : v = 0 := by simpa using hmem
      exact hv0 this
    have hJprop : J ≠ Finset.univ := by
      intro h
      rw [h] at hi0
      exact hi0 (Finset.mem_univ i0)
    have hstrict : J.card + 1 ≤ finrank K ↥P :=
      strict_of_not_tight E hHall hno hJne hJprop
    have hPQd : finrank K ↥(P ⊓ Q) = 1 := by
      rw [hPQ]
      exact hQdim
    omega
  · have hPQ : P ⊓ Q = ⊥ := by
      apply le_antisymm _ bot_le
      rintro x ⟨hxP, hxQ⟩
      rcases Submodule.mem_span_singleton.mp hxQ with ⟨c, hc⟩
      by_cases hc0 : c = 0
      · have hx0 : x = 0 := by
          rw [← hc, hc0, zero_smul]
        rw [hx0]
        exact Submodule.zero_mem ⊥
      · exfalso
        apply hmem
        have hvc : v = c⁻¹ • x := by
          rw [← hc]
          simp [hc0]
        rw [hvc]
        exact P.smul_mem _ hxP
    have hPQd : finrank K ↥(P ⊓ Q) = 0 := by
      rw [hPQ]
      simp
    have hHallJ : J.card ≤ finrank K ↥P := hHall J
    omega

/-- If `q v = 0`, `v ≠ 0`, the `w i` are independent and `q (v' i) = w i`, then
`{v} ∪ {v' i}` is independent. -/
theorem linearIndependent_option_of_quotient
    {Q : Type*} [AddCommGroup Q] [Module K Q]
    (q : V →ₗ[K] Q) {v : V} (hv : q v = 0) (hv0 : v ≠ 0)
    {ι' : Type*} [Fintype ι'] {w : ι' → Q} (hw : LinearIndependent K w)
    {v' : ι' → V} (hv' : ∀ i, q (v' i) = w i) :
    LinearIndependent K (fun o : Option ι' => match o with | none => v | some i => v' i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hsum
  have hq : (∑ i : ι', g (some i) • w i) = 0 := by
    have h := congrArg q hsum
    rw [map_sum] at h
    simp only [map_smul, map_zero] at h
    rw [Fintype.sum_option] at h
    simpa [hv, hv'] using h
  have hw' : ∀ i, g (some i) = 0 := by
    rw [Fintype.linearIndependent_iff] at hw
    exact hw (fun i => g (some i)) hq
  intro o
  cases o with
  | none =>
      have hsum' : g none • v = 0 := by
        rw [Fintype.sum_option] at hsum
        simpa [hw'] using hsum
      rcases smul_eq_zero.mp hsum' with h | h
      · exact h
      · exact absurd h hv0
  | some i => exact hw' i

/-- **Gluing lemma.**  If `u` is independent and killed by `q`, `w` is independent
in the target of `q`, and the `v' b` lift `w b`, then
`Sum.elim u v'` is independent.  Both branches of Rado's induction reduce to this. -/
theorem linearIndependent_sum_of_quotient
    {Q : Type*} [AddCommGroup Q] [Module K Q]
    (q : V →ₗ[K] Q) {α β : Type*} [Fintype α] [Fintype β]
    {u : α → V} (hu : LinearIndependent K u) (huq : ∀ a, q (u a) = 0)
    {w : β → Q} (hw : LinearIndependent K w)
    {v' : β → V} (hv' : ∀ b, q (v' b) = w b) :
    LinearIndependent K (fun o : α ⊕ β => Sum.elim u v' o) := by
  rw [Fintype.linearIndependent_iff]
  intro g hsum
  have hq : (∑ b : β, g (Sum.inr b) • w b) = 0 := by
    have h := congrArg q hsum
    rw [map_sum] at h
    simp only [map_smul, map_zero] at h
    rw [Fintype.sum_sum_type] at h
    simpa [huq, hv'] using h
  have hw' : ∀ b, g (Sum.inr b) = 0 := by
    rw [Fintype.linearIndependent_iff] at hw
    exact hw (fun b => g (Sum.inr b)) hq
  intro o
  cases o with
  | inl a =>
      have hsum' : (∑ a : α, g (Sum.inl a) • u a) = 0 := by
        rw [Fintype.sum_sum_type] at hsum
        simpa [hw'] using hsum
      rw [Fintype.linearIndependent_iff] at hu
      exact hu (fun a => g (Sum.inl a)) hsum' a
  | inr b => exact hw' b

/-- Dimension formula for a quotient restricted to a superspace:
`dim (W.map (mkQ P)) + dim P = dim W` when `P ≤ W`. -/
theorem finrank_map_mkQ_add (P W : Submodule K V) (h : P ≤ W) :
    finrank K ↥(W.map (Submodule.mkQ P)) + finrank K ↥P = finrank K ↥W := by
  have hrank := LinearMap.finrank_range_add_finrank_ker
    ((Submodule.mkQ P).comp W.subtype)
  have hrange : LinearMap.range ((Submodule.mkQ P).comp W.subtype)
      = W.map (Submodule.mkQ P) := by
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      exact Submodule.mem_map.mpr ⟨w, w.2, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w, hw⟩, rfl⟩
  have hker : LinearMap.ker ((Submodule.mkQ P).comp W.subtype) = P.comap W.subtype := by
    ext x
    constructor
    · intro hx
      have h0 : (Submodule.mkQ P) (x : V) = 0 := hx
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
      exact h0
    · intro hx
      have h0 : (x : V) ∈ P := hx
      show (Submodule.mkQ P) (x : V) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact h0
  have hfin : finrank K ↥(LinearMap.ker ((Submodule.mkQ P).comp W.subtype))
      = finrank K ↥P := by
    rw [hker]
    exact (Submodule.comapSubtypeEquivOfLe h).finrank_eq
  rw [hrange, hfin] at hrank
  exact hrank

/-- Hall survives quotienting by a tight set: for `J` disjoint from the tight `S`,
the image of `∑_{i ∈ J} E i` in `V / ∑_{i ∈ S} E i` has dimension at least `|J|`. -/
theorem hall_quotient_of_tight (E : ι → Submodule K V)
    (hHall : ∀ J : Finset ι, J.card ≤ finrank K ↥(J.sup E))
    {S J : Finset ι} (hS : finrank K ↥(S.sup E) = S.card) (hdisj : Disjoint S J) :
    J.card ≤ finrank K ↥((J.sup E).map (Submodule.mkQ (S.sup E))) := by
  let P : Submodule K V := S.sup E
  let W : Submodule K V := (S ∪ J).sup E
  have hPle : P ≤ W := Finset.sup_mono (Finset.subset_union_left)
  have hmap : (J.sup E).map (Submodule.mkQ P) = W.map (Submodule.mkQ P) := by
    show (J.sup E).map (Submodule.mkQ P) = ((S ∪ J).sup E).map (Submodule.mkQ P)
    rw [Finset.sup_union]
    rw [Submodule.map_sup]
    have hbot : P.map (Submodule.mkQ P) = ⊥ := by
      apply le_antisymm
      · rw [Submodule.map_le_iff_le_comap, Submodule.comap_bot, Submodule.ker_mkQ]
      · exact bot_le
    rw [hbot, bot_sup_eq]
  have hdim := finrank_map_mkQ_add P W hPle
  have hstrict := hall_sup_of_tight E hHall hS hdisj
  have hstrict' : finrank K ↥P + J.card ≤ finrank K ↥W := by
    simpa [P, W] using hstrict
  rw [hmap]
  change J.card ≤ finrank K ↥(W.map (Submodule.mkQ P))
  have h3 : J.card + finrank K ↥P ≤ finrank K ↥(W.map (Submodule.mkQ P)) + finrank K ↥P := by
    rw [hdim]
    omega
  exact Nat.le_of_add_le_add_right h3

/-- The bijection `Option {i // i ≠ i0} ≃ ι`: `none ↦ i0`, `some j ↦ j.val`. -/
def optionEquiv (i0 : ι) : Option {i : ι // i ≠ i0} ≃ ι where
  toFun o := match o with
    | none => i0
    | some j => j.val
  invFun i := if h : i = i0 then none else some ⟨i, h⟩
  left_inv o := by
    cases o with
    | none => simp
    | some j =>
        have h : j.val ≠ i0 := j.2
        simp only [dif_neg h]
  right_inv i := by
    by_cases h : i = i0
    · simp [h]
    · simp [h]

@[simp]
theorem optionEquiv_apply_none (i0 : ι) : optionEquiv i0 none = i0 := rfl

@[simp]
theorem optionEquiv_apply_some (i0 : ι) (j : {i : ι // i ≠ i0}) :
    optionEquiv i0 (some j) = j.val := rfl


end Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.SelectionCriterion


namespace Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.SelectionCriterion

open Module

universe u v

variable {K : Type*} [Field K]
variable {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A linear map commutes with finite suprema of submodules. -/
theorem map_finset_sup {W : Type*} [AddCommGroup W] [Module K W]
    (q : V →ₗ[K] W) (E : ι → Submodule K V) (J : Finset ι) :
    (J.sup E).map q = J.sup (fun i => (E i).map q) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sup_insert, Submodule.map_sup, ih]

/-- **Rado's theorem (linear form).** Hall's condition gives independent representatives. -/
theorem rado {ι : Type u} [Fintype ι] [DecidableEq ι]
    (E : ι → Submodule K V) (hHall : ∀ J : Finset ι, J.card ≤ finrank K ↥(J.sup E)) :
    ∃ v : ι → V, (∀ i, v i ∈ E i) ∧ LinearIndependent K v := by
  classical
  let P : ℕ → Prop := fun n =>
    ∀ (V' : Type v) [AddCommGroup V'] [Module K V'] [FiniteDimensional K V'],
      ∀ (ι' : Type u) [Fintype ι'] [DecidableEq ι'], Fintype.card ι' = n →
      ∀ (E : ι' → Submodule K V'),
        (∀ J : Finset ι', J.card ≤ finrank K ↥(J.sup E)) →
        ∃ v : ι' → V', (∀ i, v i ∈ E i) ∧ LinearIndependent K v
  have H : ∀ n, P n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro V' _ _ _ ι' _ _ hcard E hHall
      by_cases hne : Nonempty ι'
      · obtain ⟨i0⟩ := hne
        by_cases hno : ∀ S : Finset ι', S.Nonempty → S ≠ Finset.univ →
            finrank K ↥(S.sup E) ≠ S.card
        · -- no proper tight set
          obtain ⟨v, hv, hv0⟩ := exists_nonzero E hHall i0
          let Q : Submodule K V' := Submodule.span K ({v} : Set V')
          let q : V' →ₗ[K] V' ⧸ Q := Submodule.mkQ Q
          let C := {i : ι' // i ≠ i0}
          let E' : C → Submodule K (V' ⧸ Q) := fun i => (E i.val).map q
          have hq : q v = 0 := by
            change (Submodule.mkQ Q) v = 0
            rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
            exact Submodule.subset_span (Set.mem_singleton v)
          have hHall' : ∀ J : Finset C, J.card ≤ finrank K ↥(J.sup E') := by
            intro J
            have hJcard : (J.image Subtype.val).card = J.card :=
              Finset.card_image_of_injective _ Subtype.val_injective
            have hi0 : i0 ∉ J.image Subtype.val := by
              simp only [Finset.mem_image]
              rintro ⟨c, -, hc⟩
              exact c.2 hc
            have h := hall_quotient_of_no_tight E hHall hno hv0
              (i0 := i0) (v := v) (J := J.image Subtype.val) hi0
            rw [hJcard] at h
            have hsup : ((J.image Subtype.val).sup E).map q = J.sup E' := by
              rw [Finset.sup_image]
              exact map_finset_sup q (fun i => E i.val) J
            rwa [hsup] at h
          have hcardC : Fintype.card C < n := by
            have hlt : Fintype.card {i : ι' // i ≠ i0} < Fintype.card ι' :=
              Fintype.card_subtype_lt (p := fun i => i ≠ i0) (x := i0) (by simp)
            rwa [hcard] at hlt
          obtain ⟨w, hwmem, hwind⟩ := ih (Fintype.card C) hcardC (V' ⧸ Q) C rfl E' hHall'
          have hchoice : ∀ i : C, ∃ e ∈ E i.val, q e = w i := fun i =>
            Submodule.mem_map.mp (hwmem i)
          choose e he_mem he_q using hchoice
          let f : Option C → V' := fun o => match o with
            | none => v
            | some j => e j
          have hf : LinearIndependent K f := by
            have h := linearIndependent_option_of_quotient (q := q) (v := v) hq hv0
              (w := w) hwind (v' := e) he_q
            simpa [f] using h
          have hfin : LinearIndependent K (fun i => f ((optionEquiv (ι := ι') i0).symm i)) := by
            have h := hf.comp (optionEquiv (ι := ι') i0).symm
              (optionEquiv (ι := ι') i0).symm.injective
            simpa [Function.comp_def] using h
          refine ⟨fun i => f ((optionEquiv (ι := ι') i0).symm i), ?_, hfin⟩
          intro i
          cases hτ : (optionEquiv (ι := ι') i0).symm i with
          | none =>
              have hi : i = i0 := by
                have h := Equiv.apply_symm_apply (optionEquiv (ι := ι') i0) i
                rw [hτ] at h
                rw [optionEquiv_apply_none] at h
                exact h.symm
              subst hi
              simpa [f, optionEquiv] using hv
          | some j =>
              have hi : i = j.val := by
                have h := Equiv.apply_symm_apply (optionEquiv (ι := ι') i0) i
                rw [hτ] at h
                rw [optionEquiv_apply_some] at h
                exact h.symm
              subst hi
              simpa [f, optionEquiv, dif_neg j.2] using he_mem j
        · -- a proper nonempty tight set exists
          push Not at hno
          obtain ⟨S, hSne, hSprop, htight⟩ := hno
          have hxS : ∃ x, x ∉ S := by
            by_contra h
            exact hSprop (Finset.eq_univ_iff_forall.mpr (fun x => by
              by_contra hx
              exact h ⟨x, hx⟩))
          obtain ⟨x, hxS⟩ := hxS
          have hcardS : Fintype.card {i : ι' // i ∈ S} < n := by
            have hlt : Fintype.card {i : ι' // i ∈ S} < Fintype.card ι' :=
              Fintype.card_subtype_lt (p := fun i => i ∈ S) (x := x) hxS
            rwa [hcard] at hlt
          have hHallS : ∀ J : Finset {i : ι' // i ∈ S},
              J.card ≤ finrank K ↥(J.sup (fun i => E i.val)) := by
            intro J
            have h := hHall (J.image Subtype.val)
            rw [Finset.card_image_of_injective _ Subtype.val_injective] at h
            have hsup : (J.image Subtype.val).sup E = J.sup (fun i => E i.val) := by
              rw [Finset.sup_image]
              rfl
            rwa [hsup] at h
          obtain ⟨vS, hvS_mem, hvS_ind⟩ := ih (Fintype.card {i : ι' // i ∈ S}) hcardS V'
            {i : ι' // i ∈ S} rfl (fun i => E i.val) hHallS
          let C := {i : ι' // i ∉ S}
          let Q : Submodule K V' := S.sup E
          let q : V' →ₗ[K] V' ⧸ Q := Submodule.mkQ Q
          let E' : C → Submodule K (V' ⧸ Q) := fun i => (E i.val).map q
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
            have h := hall_quotient_of_tight E hHall htight hdisj (J := J.image Subtype.val)
            rw [hJcard] at h
            have hsup : ((J.image Subtype.val).sup E).map q = J.sup E' := by
              rw [Finset.sup_image]
              exact map_finset_sup q (fun i => E i.val) J
            rwa [hsup] at h
          obtain ⟨y, hyS⟩ := hSne
          have hcardC : Fintype.card C < n := by
            have hlt : Fintype.card {i : ι' // i ∉ S} < Fintype.card ι' :=
              Fintype.card_subtype_lt (p := fun i => i ∉ S) (x := y) (by simpa using hyS)
            rwa [hcard] at hlt
          obtain ⟨w, hwmem, hwind⟩ := ih (Fintype.card C) hcardC (V' ⧸ Q) C rfl E' hHallC
          have hchoice : ∀ i : C, ∃ e ∈ E i.val, q e = w i := fun i =>
            Submodule.mem_map.mp (hwmem i)
          choose e he_mem he_q using hchoice
          have huq : ∀ s : {i : ι' // i ∈ S}, q (vS s) = 0 := by
            intro s
            change (Submodule.mkQ Q) (vS s) = 0
            rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
            exact Finset.le_sup (f := E) s.2 (hvS_mem s)
          have hf : LinearIndependent K
              (fun o : {i : ι' // i ∈ S} ⊕ C => Sum.elim vS e o) :=
            linearIndependent_sum_of_quotient (q := q) (u := vS) hvS_ind huq
              (w := w) hwind (v' := e) he_q
          let τ : {i : ι' // i ∈ S} ⊕ C ≃ ι' := Equiv.sumCompl (fun i => i ∈ S)
          refine ⟨fun i => Sum.elim vS e (τ.symm i), ?_, ?_⟩
          · intro i
            cases hτ : τ.symm i with
            | inl s =>
                have hi : i = s.val := by
                  have h := Equiv.apply_symm_apply τ i
                  rw [hτ] at h
                  rw [Equiv.sumCompl_apply_inl] at h
                  exact h.symm
                subst hi
                simpa [hτ] using hvS_mem s
            | inr c =>
                have hi : i = c.val := by
                  have h := Equiv.apply_symm_apply τ i
                  rw [hτ] at h
                  rw [Equiv.sumCompl_apply_inr] at h
                  exact h.symm
                subst hi
                simpa [hτ] using he_mem c
          · have h := hf.comp τ.symm τ.symm.injective
            simpa [Function.comp_def] using h
      · haveI : IsEmpty ι' := ⟨fun i => hne ⟨i⟩⟩
        refine ⟨fun i => (isEmptyElim i), ?_, ?_⟩
        · intro i
          exact isEmptyElim i
        · rw [Fintype.linearIndependent_iff]
          intro g _ i
          exact isEmptyElim i
  exact H (Fintype.card ι) V ι rfl E hHall

/-- Exact criterion for independent column representatives from a finite family. -/
theorem rado_iff {ι : Type u} [Fintype ι] [DecidableEq ι] (E : ι → Submodule K V) :
    (∃ v : ι → V, (∀ i, v i ∈ E i) ∧ LinearIndependent K v) ↔
      ∀ J : Finset ι, J.card ≤ finrank K ↥(J.sup E) := by
  constructor
  · rintro ⟨v, hv, hli⟩
    exact hall_of_independent E v hv hli
  · exact rado E

/-- At a fixed frequency, independent columns are equivalent to Hall's
condition on the ranges of the column evaluation maps. -/
theorem exists_coeff_at_point_iff_hall {ι S : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup S] [Module K S] (ev : ι → S →ₗ[K] V) :
    (∃ c : ι → S, LinearIndependent K (fun i => ev i (c i))) ↔
      ∀ J : Finset ι, J.card ≤ finrank K ↥(J.sup (fun i => (ev i).range)) := by
  constructor
  · rintro ⟨c, hc⟩
    exact (rado_iff (fun i => (ev i).range)).mp
      ⟨fun i => ev i (c i), fun i => ⟨c i, rfl⟩, hc⟩
  · intro h
    obtain ⟨v, hv, hli⟩ := (rado_iff (fun i => (ev i).range)).mpr h
    choose c hc using hv
    have heq : (fun i => ev i (c i)) = v := funext hc
    exact ⟨c, heq.symm ▸ hli⟩

/-- Every tight label set is contained in one greatest tight set. -/
theorem exists_greatest_tight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → Submodule K V) (hHall : ∀ J : Finset ι, J.card ≤ finrank K ↥(J.sup E)) :
    ∃ B : Finset ι, finrank K ↥(B.sup E) = B.card ∧
      ∀ J : Finset ι, finrank K ↥(J.sup E) = J.card → J ⊆ B := by
  classical
  have union_tight (T : Finset (Finset ι))
      (hT : ∀ J ∈ T, finrank K ↥(J.sup E) = J.card) :
      finrank K ↥((T.sup id).sup E) = (T.sup id).card := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert A T hA ih =>
      have ht := ih (fun J hJ => hT J (Finset.mem_insert_of_mem hJ))
      have ha := hT A (Finset.mem_insert_self A T)
      rw [Finset.sup_insert]
      exact tight_union E hHall ha ht
  let T := Finset.univ.filter (fun J : Finset ι => finrank K ↥(J.sup E) = J.card)
  refine ⟨T.sup id, union_tight T (fun J hJ => (Finset.mem_filter.mp hJ).2), ?_⟩
  intro J hJ
  have hmem : J ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ J, hJ⟩
  exact Finset.le_sup (f := id) hmem

/-- 全局独立代表在每个频率点给出逐点 Hall 条件。 -/
theorem global_independence_implies_pointwise_hall {ι S X : Type*}
    [Fintype ι] [DecidableEq ι] [AddCommGroup S] [Module K S]
    (ev : X → ι → S →ₗ[K] V)
    (h : ∃ c : ι → S, ∀ z : X, LinearIndependent K (fun i => ev z i (c i))) :
    ∀ z : X, ∀ J : Finset ι, J.card ≤
      finrank K ↥(J.sup (fun i => (ev z i).range)) := by
  rintro z J
  exact (exists_coeff_at_point_iff_hall (K := K) (ev z)).mp
    ⟨h.choose, h.choose_spec z⟩ J


/-- 坏轨迹被一个非零多项式包含时，取该多项式不消失的参数即得全局独立代表。 -/
theorem global_of_bad_locus_polynomial {ι S X : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup S] [Module K S] {m : ℕ}
    (ev : X → ι → S →ₗ[K] V) (decode : (Fin m → K) → ι → S)
    (P : MvPolynomial (Fin m) K) (hP : ∃ t, MvPolynomial.eval t P ≠ 0)
    (hbad : ∀ t : Fin m → K, ∀ z : X,
      ¬ LinearIndependent K (fun i => ev z i (decode t i)) →
        MvPolynomial.eval t P = 0) :
    ∃ c : ι → S, ∀ z : X, LinearIndependent K (fun i => ev z i (c i)) := by
  obtain ⟨t, ht⟩ := hP
  exact ⟨decode t, fun z => by
    by_contra h
    exact ht (hbad t z h)⟩

end Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.SelectionCriterion

