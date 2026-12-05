import Q1.Section06_Kronecker.Subsection02_Combinatorics.R06_02_02_PrefixCriterion.PolynomialRankProfile

/-! The linear constraints on a degree-`e` right-block section and the
nesting of their evaluated images, including at infinity. -/

namespace Q1.Section06_Kronecker.Subsection02_Combinatorics.PrefixCriterion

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

end Q1.Section06_Kronecker.Subsection02_Combinatorics.PrefixCriterion
