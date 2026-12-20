import Mathlib

/-!
# Pinned DEC, interface 2: the truncation-quotient isomorphism

Finite coefficient chains for the pencil `P(t) = tH - G`:

* `chainK H G d` : chains `v : Fin (d+1) → T` with `G v₀ = 0`, `G v_{i+1} = H v_i`, `H v_d = 0`.
* `snocLM d` : append a zero (`K_d → K_{d+1}`).
* `consLM d` : prepend a zero (the image is `t K_d` inside `K_{d+1}`).
* `top H G d` : the top coefficient `v_d`.

Main theorem `quot_equiv`: the natural map `[f] ↦ [top f]` is an isomorphism
`K_{d+1} / (K_d + tK_d) ≃ im τ_{d+1} / im τ_d`; the interface property is `quot_equiv_mk`.
-/

open Module

variable {k T Y : Type*} [Field k]
  [AddCommGroup T] [Module k T] [AddCommGroup Y] [Module k Y]

namespace Q1.Section04_KroneckerDynamicProgramming.Subsection01_KroneckerDecomposition.KroneckerDecomposition.PinnedChains

/-- The chain equations `G v₀ = 0`, `G v_{i+1} = H v_i`, `H v_d = 0`. -/
def chainK (H G : T →ₗ[k] Y) (d : ℕ) : Submodule k (Fin (d+1) → T) where
  carrier := {v | G (v 0) = 0 ∧
    (∀ i : Fin d, G (v i.succ) = H (v i.castSucc)) ∧ H (v (Fin.last d)) = 0}
  zero_mem' := ⟨map_zero G, fun i => by simp, map_zero H⟩
  add_mem' := by
    rintro a b ⟨ha0, hai, had⟩ ⟨hb0, hbi, hbd⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [Pi.add_apply, map_add, ha0, hb0, add_zero]
    · intro i
      rw [Pi.add_apply, Pi.add_apply, map_add, map_add, hai i, hbi i]
    · rw [Pi.add_apply, map_add, had, hbd, add_zero]
  smul_mem' := by
    rintro c a ⟨ha0, hai, had⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [Pi.smul_apply, map_smul, ha0, smul_zero]
    · intro i
      rw [Pi.smul_apply, Pi.smul_apply, map_smul, map_smul, hai i]
    · rw [Pi.smul_apply, map_smul, had, smul_zero]

lemma mem_chainK (H G : T →ₗ[k] Y) (d : ℕ) (v : Fin (d+1) → T) :
    v ∈ chainK H G d ↔ G (v 0) = 0 ∧
      (∀ i : Fin d, G (v i.succ) = H (v i.castSucc)) ∧ H (v (Fin.last d)) = 0 :=
  Iff.rfl

/-- Append a zero: `K_d → K_{d+1}`. -/
def snocLM (n : ℕ) : (Fin (n+1) → T) →ₗ[k] (Fin (n+2) → T) where
  toFun v := Fin.snoc (α := fun _ => T) v 0
  map_add' := by
    intro a b
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp [Fin.snoc_last]
    · intro j; simp [Fin.snoc_castSucc]
  map_smul' := by
    intro c a
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp [Fin.snoc_last]
    · intro j; simp [Fin.snoc_castSucc]

/-- Prepend a zero: the image is `t K_d` inside `K_{d+1}`. -/
def consLM (n : ℕ) : (Fin (n+1) → T) →ₗ[k] (Fin (n+2) → T) where
  toFun v := Fin.cons (α := fun _ => T) 0 v
  map_add' := by
    intro a b
    funext i
    refine Fin.cases ?_ ?_ i
    · simp [Fin.cons_zero]
    · intro j; simp [Fin.cons_succ]
  map_smul' := by
    intro c a
    funext i
    refine Fin.cases ?_ ?_ i
    · simp [Fin.cons_zero]
    · intro j; simp [Fin.cons_succ]

/-- Top coefficient `v_d`. -/
def top (H G : T →ₗ[k] Y) (d : ℕ) : chainK H G d →ₗ[k] T where
  toFun v := v.1 (Fin.last d)
  map_add' := by intro a b; rfl
  map_smul' := by intro c a; rfl

@[simp] lemma top_apply {H G : T →ₗ[k] Y} {d : ℕ} (v : chainK H G d) :
    top H G d v = v.1 (Fin.last d) := rfl

lemma snoc_mem {H G : T →ₗ[k] Y} {d : ℕ} {v : Fin (d+1) → T} (hv : v ∈ chainK H G d) :
    snocLM (k := k) (T := T) d v ∈ chainK H G (d+1) := by
  rw [mem_chainK H G d v] at hv
  obtain ⟨h0, hi, hd⟩ := hv
  refine ⟨?_, ?_, ?_⟩
  · have hz : (0 : Fin (d+2)) = (0 : Fin (d+1)).castSucc := by ext; rfl
    show G (Fin.snoc (α := fun _ => T) v 0 ((0 : Fin (d+1)).castSucc)) = 0
    rw [Fin.snoc_castSucc]
    exact h0
  · intro i
    refine Fin.lastCases ?_ ?_ i
    · have hs : (Fin.last d).succ = (Fin.last (d+1) : Fin (d+2)) := by ext; rfl
      show G (Fin.snoc (α := fun _ => T) v 0 ((Fin.last d).succ)) =
        H (Fin.snoc (α := fun _ => T) v 0 ((Fin.last d).castSucc))
      rw [hs, Fin.snoc_last, Fin.snoc_castSucc, map_zero, hd]
    · intro j
      have hs : (j.castSucc : Fin (d+1)).succ = (j.succ).castSucc := by ext; rfl
      show G (Fin.snoc (α := fun _ => T) v 0 ((j.castSucc).succ)) =
        H (Fin.snoc (α := fun _ => T) v 0 ((j.castSucc).castSucc))
      rw [hs, Fin.snoc_castSucc, Fin.snoc_castSucc, hi j]
  · show H (Fin.snoc (α := fun _ => T) v 0 (Fin.last (d+1) : Fin (d+2))) = 0
    rw [Fin.snoc_last, map_zero]

lemma cons_mem {H G : T →ₗ[k] Y} {d : ℕ} {v : Fin (d+1) → T} (hv : v ∈ chainK H G d) :
    consLM (k := k) (T := T) d v ∈ chainK H G (d+1) := by
  rw [mem_chainK H G d v] at hv
  obtain ⟨h0, hi, hd⟩ := hv
  refine ⟨?_, ?_, ?_⟩
  · show G (Fin.cons (α := fun _ => T) 0 v (0 : Fin (d+2))) = 0
    rw [Fin.cons_zero, map_zero]
  · intro i
    refine Fin.cases ?_ ?_ i
    · show G (Fin.cons (α := fun _ => T) 0 v ((0 : Fin (d+1)).succ)) =
        H (Fin.cons (α := fun _ => T) 0 v ((0 : Fin (d+1)).castSucc))
      have hz0 : (Fin.castSucc (0 : Fin (d+1)) : Fin (d+2)) = 0 := by ext; rfl
      rw [Fin.cons_succ, hz0, Fin.cons_zero, h0, map_zero]
    · intro j
      have hs : (j.succ : Fin (d+1)).castSucc = (j.castSucc).succ := by ext; rfl
      show G (Fin.cons (α := fun _ => T) 0 v ((j.succ).succ)) =
        H (Fin.cons (α := fun _ => T) 0 v ((j.succ).castSucc))
      rw [Fin.cons_succ, hs, Fin.cons_succ, hi j]
  · show H (Fin.cons (α := fun _ => T) 0 v (Fin.last (d+1) : Fin (d+2))) = 0
    rw [Fin.cons_last, hd]

lemma top_snoc {H G : T →ₗ[k] Y} {d : ℕ} {v : Fin (d+1) → T} (hv : v ∈ chainK H G d) :
    top H G (d+1) ⟨snocLM (k := k) (T := T) d v, snoc_mem hv⟩ = 0 := by
  show Fin.snoc (α := fun _ => T) v 0 (Fin.last (d+1) : Fin (d+2)) = 0
  rw [Fin.snoc_last]

lemma top_cons {H G : T →ₗ[k] Y} {d : ℕ} {v : Fin (d+1) → T} (hv : v ∈ chainK H G d) :
    top H G (d+1) ⟨consLM (k := k) (T := T) d v, cons_mem hv⟩ = top H G d ⟨v, hv⟩ := by
  show Fin.cons (α := fun _ => T) 0 v (Fin.last (d+1) : Fin (d+2)) = v (Fin.last d)
  rw [Fin.cons_last]

/-- A chain in `K_{d+1}` with zero top coefficient comes from `K_d` by appending a zero. -/
lemma eq_snoc_of_top_eq_zero {H G : T →ₗ[k] Y} {d : ℕ} {w : Fin (d+2) → T}
    (hw : w ∈ chainK H G (d+1)) (hlast : top H G (d+1) ⟨w, hw⟩ = 0) :
    ∃ u : chainK H G d, snocLM (k := k) (T := T) d u.1 = w := by
  rw [mem_chainK H G (d+1) w] at hw
  obtain ⟨h0, hi, hd⟩ := hw
  have hwl : w (Fin.last (d+1) : Fin (d+2)) = 0 := hlast
  let u : Fin (d+1) → T := Fin.init (α := fun _ => T) w
  have hu : u ∈ chainK H G d := by
    rw [mem_chainK H G d u]
    refine ⟨?_, ?_, ?_⟩
    · show G (w ((0 : Fin (d+1)).castSucc)) = 0
      simpa using h0
    · intro i
      have hs : (i.castSucc : Fin (d+1)).succ = (i.succ).castSucc := by ext; rfl
      have h := hi i.castSucc
      show G (Fin.init (α := fun _ => T) w i.succ) = H (Fin.init (α := fun _ => T) w i.castSucc)
      rw [show (Fin.init (α := fun _ => T) w) i.succ = w (i.succ).castSucc from rfl,
        show (Fin.init (α := fun _ => T) w) i.castSucc = w (i.castSucc).castSucc from rfl, ← hs]
      exact h
    · have h := hi (Fin.last d)
      have hzero : w (Fin.last d).succ = 0 := by
        have hs : (Fin.last d).succ = (Fin.last (d+1) : Fin (d+2)) := by ext; rfl
        rw [hs, hwl]
      rw [hzero, map_zero] at h
      show H (Fin.init (α := fun _ => T) w (Fin.last d)) = 0
      rw [show (Fin.init (α := fun _ => T) w) (Fin.last d) = w (Fin.last d).castSucc from rfl]
      exact h.symm
  refine ⟨⟨u, hu⟩, ?_⟩
  have hsnoc : Fin.snoc (α := fun _ => T) u 0 = w := by
    have hinit := Fin.snoc_init_self (α := fun _ => T) w
    rw [← hinit, hwl]
  simpa [snocLM, u] using hsnoc

variable (H G : T →ₗ[k] Y) (d : ℕ)

/-- The chain inclusion obtained by appending zero. -/
def appendZero : chainK H G d →ₗ[k] chainK H G (d+1) :=
  ((snocLM (k := k) (T := T) d).comp (chainK H G d).subtype).codRestrict
    (chainK H G (d+1)) (fun v => snoc_mem v.property)

/-- The chain inclusion corresponding to multiplication by the pencil variable. -/
def prependZero : chainK H G d →ₗ[k] chainK H G (d+1) :=
  ((consLM (k := k) (T := T) d).comp (chainK H G d).subtype).codRestrict
    (chainK H G (d+1)) (fun v => cons_mem v.property)

/-- The previous top-coefficient image as a subspace of the current image. -/
def previousTop : Submodule k ↥(top H G (d+1)).range :=
  (top H G d).range.comap (top H G (d+1)).range.subtype

/-- The top-coefficient map into the quotient by the previous image. -/
def topToQuot :
    chainK H G (d+1) →ₗ[k] ↥(top H G (d+1)).range ⧸ previousTop H G d :=
  (previousTop H G d).mkQ.comp (top H G (d+1)).rangeRestrict

lemma topToQuot_surjective : Function.Surjective (topToQuot H G d) := by
  intro z
  obtain ⟨u, rfl⟩ := (previousTop H G d).mkQ_surjective z
  obtain ⟨w, hw⟩ := u.property
  refine ⟨w, congrArg (previousTop H G d).mkQ ?_⟩
  exact Subtype.ext hw

lemma ker_topToQuot :
    (topToQuot H G d).ker = (appendZero H G d).range ⊔ (prependZero H G d).range := by
  ext w
  rw [LinearMap.mem_ker]
  change Submodule.Quotient.mk ((top H G (d+1)).rangeRestrict w) =
    (0 : ↥(top H G (d+1)).range ⧸ previousTop H G d) ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  change top H G (d+1) w ∈ (top H G d).range ↔ _
  constructor
  · rintro ⟨u, hu⟩
    have hz : top H G (d+1) (w - prependZero H G d u) = 0 := by
      rw [map_sub, show top H G (d+1) (prependZero H G d u) = top H G d u
        from top_cons u.property, hu, sub_self]
    obtain ⟨v, hv⟩ := eq_snoc_of_top_eq_zero (w - prependZero H G d u).property hz
    have heq : appendZero H G d v = w - prependZero H G d u := Subtype.ext hv
    exact Submodule.mem_sup.mpr ⟨_, ⟨v, rfl⟩, _, ⟨u, rfl⟩,
      by rw [heq, sub_add_cancel]⟩
  · intro hw
    obtain ⟨_, ⟨v, rfl⟩, _, ⟨u, rfl⟩, h⟩ := Submodule.mem_sup.mp hw
    refine ⟨u, ?_⟩
    rw [← h, map_add,
      show top H G (d+1) (appendZero H G d v) = 0 from top_snoc v.property,
      show top H G (d+1) (prependZero H G d u) = top H G d u from top_cons u.property,
      zero_add]

/-- The induced map on coefficient classes. -/
def quotientTop :
    (chainK H G (d+1) ⧸ ((appendZero H G d).range ⊔ (prependZero H G d).range)) →ₗ[k]
      (↥(top H G (d+1)).range ⧸ previousTop H G d) :=
  ((appendZero H G d).range ⊔ (prependZero H G d).range).liftQ (topToQuot H G d)
    (ker_topToQuot H G d).ge

/-- The natural truncation-quotient equivalence, induced by the top coefficient. -/
noncomputable def quot_equiv :
    (chainK H G (d+1) ⧸ ((appendZero H G d).range ⊔ (prependZero H G d).range)) ≃ₗ[k]
      (↥(top H G (d+1)).range ⧸ previousTop H G d) :=
  LinearEquiv.ofBijective (quotientTop H G d) (by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      apply le_antisymm _ bot_le
      intro z hz
      obtain ⟨w, rfl⟩ :=
        ((appendZero H G d).range ⊔ (prependZero H G d).range).mkQ_surjective z
      change topToQuot H G d w = 0 at hz
      have hw : w ∈ (topToQuot H G d).ker := hz
      rw [ker_topToQuot] at hw
      change Submodule.Quotient.mk w =
        (0 : chainK H G (d+1) ⧸ ((appendZero H G d).range ⊔ (prependZero H G d).range))
      rw [Submodule.Quotient.mk_eq_zero]
      exact hw
    · intro z
      obtain ⟨w, hw⟩ := topToQuot_surjective H G d z
      exact ⟨Submodule.Quotient.mk w, hw⟩)

@[simp] theorem quot_equiv_mk (w : chainK H G (d+1)) :
    quot_equiv H G d (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk ((top H G (d+1)).rangeRestrict w) := by
  rfl

/-- At degree zero the coefficient gives an equivalence with its image. -/
noncomputable def zero_equiv : chainK H G 0 ≃ₗ[k] ↥(top H G 0).range :=
  LinearEquiv.ofInjective (top H G 0) (by
    intro a b h
    apply Subtype.ext
    funext i
    have hi : i = Fin.last 0 := by
      apply Fin.ext
      have hlt := i.isLt
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hlt)
    rw [hi]
    exact h)

end Q1.Section04_KroneckerDynamicProgramming.Subsection01_KroneckerDecomposition.KroneckerDecomposition.PinnedChains
