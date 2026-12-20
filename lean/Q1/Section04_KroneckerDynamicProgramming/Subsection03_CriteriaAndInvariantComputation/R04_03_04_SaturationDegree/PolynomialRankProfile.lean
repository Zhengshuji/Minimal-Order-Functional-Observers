import Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.R04_03_03_PrefixCriterion.Main
import Mathlib.Algebra.Polynomial.Reverse
import Q1.Section04_KroneckerDynamicProgramming.Tools.RankDrop

/-! A polynomial evaluation matrix has an attained generic rank. The all-frequency
capacity test only needs that rank, its finite affine rank-drop set, and the
separately evaluated matrix at infinity. -/

namespace Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.SaturationDegree

open Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.PrefixCriterion

open Q1.Section04_KroneckerDynamicProgramming.Tools.RankDrop
  (finite_low_rank_frequencies)

theorem exists_finite_rank_profile {F : Type} [Field F] {rows cols : ℕ}
    (M : Matrix (Fin rows) (Fin cols) (Polynomial F))
    (infty : Matrix (Fin rows) (Fin cols) F) :
    ∃ g : ℕ, ∃ E : Finset F,
      (∃ x : F, (M.map (Polynomial.eval x)).rank = g) ∧
      (∀ x : F, (M.map (Polynomial.eval x)).rank ≤ g) ∧
      (∀ x : F, x ∈ E ↔ (M.map (Polynomial.eval x)).rank < g) ∧
      ∀ j : ℕ, (j ≤ infty.rank ∧ ∀ x : F, j ≤ (M.map (Polynomial.eval x)).rank) ↔
        j ≤ infty.rank ∧ j ≤ g ∧ ∀ x ∈ E, j ≤ (M.map (Polynomial.eval x)).rank := by
  classical
  let rankAt (x : F) := (M.map (Polynomial.eval x)).rank
  let attained := fun g => ∃ x : F, rankAt x = g
  have hwidth (x : F) : rankAt x ≤ cols := by
    simpa using Matrix.rank_le_card_width (M.map (Polynomial.eval x))
  let g := Nat.findGreatest attained cols
  have hg : attained g := Nat.findGreatest_spec (P := attained) (hwidth 0) ⟨0, rfl⟩
  have hmax (x : F) : rankAt x ≤ g :=
    Nat.le_findGreatest (P := attained) (hwidth x) ⟨x, rfl⟩
  obtain ⟨x₀, hx₀⟩ := hg
  have hfinite : {x : F | rankAt x < g}.Finite :=
    finite_low_rank_frequencies M ⟨x₀, hx₀.ge⟩
  refine ⟨g, hfinite.toFinset, ⟨x₀, hx₀⟩, hmax, fun _ => hfinite.mem_toFinset, fun j => ?_⟩
  constructor
  · rintro ⟨hinfty, h⟩
    exact ⟨hinfty, hx₀ ▸ h x₀, fun x _ => h x⟩
  · rintro ⟨hinfty, hj, h⟩
    refine ⟨hinfty, fun x => ?_⟩
    by_cases hx : rankAt x < g
    · exact h x (hfinite.mem_toFinset.mpr hx)
    · exact hj.trans (Nat.le_of_not_gt hx)

/-- A nonzero polynomial section of degree at most `d`, with its degree-`d`
coefficient giving the value at infinity, is nowhere zero on the projective
line exactly when `d = 0`. -/
theorem nowhere_zero_polynomial_section_iff {F : Type} [Field F] [IsAlgClosed F]
    {p : Polynomial F} (hp : p ≠ 0) {d : ℕ} (hle : p.natDegree ≤ d) :
    ((∀ x : F, p.eval x ≠ 0) ∧ p.coeff d ≠ 0) ↔ d = 0 := by
  constructor
  · rintro ⟨haffine, hinfty⟩
    have hdeg : p.degree = 0 := by
      by_contra hn
      obtain ⟨x, hx⟩ := IsAlgClosed.exists_root p hn
      exact haffine x hx
    exact Nat.eq_zero_of_le_zero ((Polynomial.le_natDegree_of_ne_zero hinfty).trans
      ((Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr hdeg.le).le))
  · rintro rfl
    have hconst : p = Polynomial.C (p.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hle)
    have hn : p.coeff 0 ≠ 0 := fun h => hp (hconst.trans (by simp [h]))
    refine ⟨fun x => ?_, hn⟩
    have he : p.eval x = p.coeff 0 :=
      (congrArg (Polynomial.eval x) hconst).trans Polynomial.eval_C
    exact he ▸ hn

/-- Evaluation of a frame for maps of a degree-`e` line into the right-block
rows of degrees `a`. The point at infinity is represented by `none` and affine points by `some x`.
The input consists of the affine polynomials in the given frame. -/
noncomputable def rightBlockSectionEval {F : Type} [Field F] {rows cols : ℕ}
    (a : Fin rows → ℕ) (e : ℕ)
    (M : Matrix (Fin rows) (Fin cols) (Polynomial F)) :
    Option F → Matrix (Fin rows) (Fin cols) F
  | some x => M.map (Polynomial.eval x)
  | none => fun i j => if e ≤ a i then (M i j).coeff (a i - e) else 0

/-- Polynomial frame in the reciprocal chart. The reflection uses each
row's prescribed degree, including the rows where it is larger than the
actual degree of a polynomial. -/
noncomputable def rightBlockSectionReciprocal {F : Type} [Field F] {rows cols : ℕ}
    (a : Fin rows → ℕ) (e : ℕ)
    (M : Matrix (Fin rows) (Fin cols) (Polynomial F)) :
    Matrix (Fin rows) (Fin cols) (Polynomial F) :=
  fun i j => if e ≤ a i then (M i j).reflect (a i - e) else 0

theorem rightBlockSectionReciprocal_eval_zero {F : Type} [Field F] {rows cols : ℕ}
    (a : Fin rows → ℕ) (e : ℕ) (M : Matrix (Fin rows) (Fin cols) (Polynomial F)) :
    (rightBlockSectionReciprocal a e M).map (Polynomial.eval 0) =
      rightBlockSectionEval a e M none := by
  ext i j
  by_cases hi : e ≤ a i
  · simp only [rightBlockSectionReciprocal, rightBlockSectionEval, hi, ite_true, Matrix.map_apply]
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_reflect, Polynomial.revAt_le (Nat.zero_le _), Nat.sub_zero]
  · simp [rightBlockSectionReciprocal, rightBlockSectionEval, hi]

/-- The two evaluation charts agree on their overlap after the monomial
change of row trivialization, for any degree-bounded frame. -/
theorem rightBlockSection_chart_overlap {F : Type} [Field F] {rows cols : ℕ}
    (a : Fin rows → ℕ) (e : ℕ) (M : Matrix (Fin rows) (Fin cols) (Polynomial F))
    (hdegree : ∀ i j, (M i j).natDegree ≤ a i - e)
    (hzero : ∀ i j, a i < e → M i j = 0)
    (x : F) (hx : x ≠ 0) (i : Fin rows) (j : Fin cols) :
    ((rightBlockSectionReciprocal a e M) i j).eval x⁻¹ * x ^ (a i - e) =
      (rightBlockSectionEval a e M (some x)) i j := by
  by_cases hi : e ≤ a i
  · letI : Invertible x := invertibleOfNonzero hx
    simpa [rightBlockSectionReciprocal, rightBlockSectionEval, hi, Polynomial.eval₂_id]
      using Polynomial.eval₂_reflect_mul_pow (RingHom.id F) x (a i - e) (M i j) (hdegree i j)
  · simp [rightBlockSectionReciprocal, rightBlockSectionEval, hi, hzero i j (Nat.lt_of_not_ge hi)]

/-- The minimum dimension of the evaluated column span is computed from its
generic affine rank, the rank-drop points, and the coefficient chart at
infinity. The frames may be padded with zero columns to a common width. -/
theorem exists_section_capacity_profile {F : Type} [Field F] {rows cols : ℕ}
    (a : Fin rows → ℕ) (frame : ℕ → Matrix (Fin rows) (Fin cols) (Polynomial F)) (e : ℕ) :
    ∃ g : ℕ, ∃ E : Finset F,
      (∃ x : F, (rightBlockSectionEval a e (frame e) (some x)).rank = g) ∧
      (∀ x : F, (rightBlockSectionEval a e (frame e) (some x)).rank ≤ g) ∧
      ∀ j : ℕ,
        j ≤ pointwiseCapacity (fun x e' => Submodule.span F
          (Set.range (rightBlockSectionEval a e' (frame e') x).col)) e ↔
        j ≤ (rightBlockSectionEval a e (frame e) none).rank ∧ j ≤ g ∧
          ∀ x ∈ E, j ≤ (rightBlockSectionEval a e (frame e) (some x)).rank := by
  let V := fun x e' => Submodule.span F (Set.range (rightBlockSectionEval a e' (frame e') x).col)
  obtain ⟨g, E, hgood, hmax, _, hprofile⟩ :=
    exists_finite_rank_profile (frame e) (rightBlockSectionEval a e (frame e) none)
  refine ⟨g, E, hgood, hmax, fun j => ?_⟩
  change j ≤ pointwiseCapacity V e ↔ _
  have hcap : j ≤ pointwiseCapacity V e ↔
      (j ≤ (rightBlockSectionEval a e (frame e) none).rank ∧
        ∀ x : F, j ≤ ((frame e).map (Polynomial.eval x)).rank) := by
    have hrank (x : Option F) := (rightBlockSectionEval a e (frame e) x).rank_eq_finrank_span_cols
    constructor
    · intro h
      have hall (x : Option F) : j ≤ (rightBlockSectionEval a e (frame e) x).rank := by
        rw [hrank x]
        exact h.trans ((pointwiseCapacity_spec V e).2 x)
      exact ⟨hall none, fun x => hall (some x)⟩
    · rintro ⟨hnone, hsome⟩
      obtain ⟨x, hx⟩ := (pointwiseCapacity_spec V e).1
      rw [← hx, ← hrank x]
      cases x with
      | none => exact hnone
      | some x => exact hsome x
  exact hcap.trans (hprofile j)

end Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.SaturationDegree
