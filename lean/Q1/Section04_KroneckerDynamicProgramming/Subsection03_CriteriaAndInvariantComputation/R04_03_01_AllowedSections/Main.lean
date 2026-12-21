import Mathlib

/-! The linear constraints on a degree-`e` right-block section and the
nesting of their evaluated images, including at infinity. -/

namespace Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.AllowedSections

variable {F : Type} [Field F] {rows : ℕ}

/-- Multiplication of each row polynomial by the same monomial. -/
noncomputable def shiftSection (h : ℕ) :
    (Fin rows → Polynomial F) →ₗ[F] (Fin rows → Polynomial F) :=
  LinearMap.piMap fun _ => LinearMap.mulLeft F (Polynomial.X ^ h)

@[simp] theorem shiftSection_apply (h : ℕ) (v : Fin rows → Polynomial F) (i : Fin rows) :
    shiftSection h v i = Polynomial.X ^ h * v i := rfl

set_option maxHeartbeats 1000000 in
/-- Section columns of degree `e` whose full space of multiples annihilates
the prescribed rows. The subspace `P` is the prescribed-row annihilator
in right-block polynomial coordinates. -/
def pinnedSectionSpace (a : Fin rows → ℕ)
    (P : Submodule F (Fin rows → Polynomial F)) (e : ℕ) :
    Submodule F (Fin rows → Polynomial F) where
  carrier := {v | (∀ i, (v i).natDegree ≤ a i - e) ∧
    (∀ i, a i < e → v i = 0) ∧ ∀ h ≤ e, shiftSection h v ∈ P}
  zero_mem' := by
    refine ⟨fun i => by simp, fun _ _ => rfl, fun h _ => ?_⟩
    rw [map_zero]
    exact P.zero_mem
  add_mem' := by
    rintro u v ⟨hu, huz, hup⟩ ⟨hv, hvz, hvp⟩
    refine ⟨fun i => (Polynomial.natDegree_add_le (u i) (v i)).trans
      (max_le (hu i) (hv i)), ?_, ?_⟩
    · intro i hi
      simp [huz i hi, hvz i hi]
    · intro h hh
      rw [map_add]
      exact P.add_mem (hup h hh) (hvp h hh)
  smul_mem' := by
    rintro c v ⟨hv, hvz, hvp⟩
    refine ⟨fun i => (Polynomial.natDegree_smul_le c (v i)).trans (hv i), ?_, ?_⟩
    · intro i hi
      simp [hvz i hi]
    · intro h hh
      rw [map_smul]
      exact P.smul_mem c (hvp h hh)

theorem pinnedSectionSpace_antitone (a : Fin rows → ℕ)
    (P : Submodule F (Fin rows → Polynomial F)) :
    Antitone (pinnedSectionSpace a P) := by
  rintro e f hef v ⟨hd, hz, hp⟩
  exact ⟨fun i => (hd i).trans (Nat.sub_le_sub_left hef _),
    fun i hi => hz i (hi.trans_le hef), fun h hh => hp h (hh.trans hef)⟩

/-- Moving a section of degree `f` to degree `e ≤ f` by a monomial shift
preserves the required prescribed-row annihilations. -/
theorem shift_mem_pinnedSectionSpace (a : Fin rows → ℕ)
    (P : Submodule F (Fin rows → Polynomial F)) {e f : ℕ} (hef : e ≤ f)
    {v : Fin rows → Polynomial F} (hv : v ∈ pinnedSectionSpace a P f) :
    shiftSection (f - e) v ∈ pinnedSectionSpace a P e := by
  obtain ⟨hd, hz, hp⟩ := hv
  refine ⟨?_, ?_, ?_⟩
  · intro i
    by_cases hi : f ≤ a i
    · have h := (Polynomial.natDegree_mul_le (p := Polynomial.X ^ (f - e)) (q := v i))
      simp only [Polynomial.natDegree_X_pow] at h
      exact h.trans (by have := hd i; omega)
    · simp [ hz i (Nat.lt_of_not_ge hi)]
  · intro i hi
    simp [ hz i (hi.trans_le hef)]
  · intro j hj
    have he : shiftSection j (shiftSection (f - e) v) = shiftSection (j + (f - e)) v := by
      funext i
      simp only [shiftSection_apply, pow_add, mul_assoc]
    rw [he]
    exact hp _ (by omega)

/-- Evaluation on the affine chart and at infinity, viewed as linear maps
on the ambient polynomial row space. -/
noncomputable def pinnedEvaluation (a : Fin rows → ℕ) (e : ℕ) :
    Option F → (Fin rows → Polynomial F) →ₗ[F] (Fin rows → F)
  | some x => LinearMap.pi fun i =>
      ((Polynomial.aeval x : Polynomial F →ₐ[F] F).toLinearMap).comp (LinearMap.proj i)
  | none => LinearMap.pi fun i =>
      if e ≤ a i then (Polynomial.lcoeff F (a i - e)).comp (LinearMap.proj i) else 0

set_option maxHeartbeats 1000000 in
/-- Evaluated allowed-section spaces are nested at every frequency.
At infinity the monomial shift, rather than bare inclusion of the
polynomial spaces, matches the prescribed leading coefficients. -/
theorem pinnedEvaluation_image_antitone (a : Fin rows → ℕ)
    (P : Submodule F (Fin rows → Polynomial F)) (x : Option F) :
    Antitone (fun e => (pinnedSectionSpace a P e).map (pinnedEvaluation a e x)) := by
  intro e f hef
  cases x with
  | some x => exact Submodule.map_mono (pinnedSectionSpace_antitone a P hef)
  | none =>
    rintro y ⟨v, hv, rfl⟩
    refine ⟨shiftSection (f - e) v, shift_mem_pinnedSectionSpace a P hef hv, ?_⟩
    funext i
    by_cases hi : f ≤ a i
    · have hi' := hef.trans hi
      have hidx : a i - e = (a i - f) + (f - e) := by omega
      simp only [pinnedEvaluation, LinearMap.pi_apply, ite_eq_left hi, ite_eq_left hi',
        LinearMap.comp_apply, LinearMap.proj_apply, Polynomial.lcoeff_apply, shiftSection_apply]
      rw [hidx, Polynomial.coeff_X_pow_mul]
    · have hz : v i = 0 := hv.2.1 i (Nat.lt_of_not_ge hi)
      by_cases he : e ≤ a i <;>
        simp [pinnedEvaluation, hi, he, hz]

/-- The evaluated allowed-section spaces as a family over the projective line. -/
noncomputable def allowedSectionFamily {F : Type} [Field F] {rows : ℕ}
    (a : Fin rows → ℕ) (P : Submodule F (Fin rows → Polynomial F)) :
    Option F → ℕ → Submodule F (Fin rows → F) :=
  fun x e => (pinnedSectionSpace a P e).map (pinnedEvaluation a e x)

/-- The finite coefficient tuple up to the ambient degree bounds is a
faithful encoding of every allowed polynomial column. -/
theorem pinnedSectionSpace_finite (a : Fin rows → ℕ)
    (P : Submodule F (Fin rows → Polynomial F)) (e : ℕ) :
    Module.Finite F (pinnedSectionSpace a P e) := by
  let U := pinnedSectionSpace a P e
  let coeffs : U →ₗ[F] ((Σ i, Fin (a i + 1)) → F) :=
    LinearMap.pi fun j => (Polynomial.lcoeff F j.2).comp ((LinearMap.proj j.1).comp U.subtype)
  apply Module.Finite.of_injective coeffs
  intro v w hvw
  apply Subtype.ext
  funext i
  ext j
  by_cases hj : j < a i + 1
  · exact congrFun hvw ⟨i, ⟨j, hj⟩⟩
  · have hj' : a i < j := by omega
    have hv : (v.val i).natDegree ≤ a i := (v.property.1 i).trans (Nat.sub_le _ _)
    have hw : (w.val i).natDegree ≤ a i := (w.property.1 i).trans (Nat.sub_le _ _)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hv.trans_lt hj'),
      Polynomial.coeff_eq_zero_of_natDegree_lt (hw.trans_lt hj')]

end Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.AllowedSections
