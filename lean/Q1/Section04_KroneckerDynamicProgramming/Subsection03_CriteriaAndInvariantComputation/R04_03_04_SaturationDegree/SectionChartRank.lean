import Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.R04_03_04_SaturationDegree.PolynomialRankProfile
import Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.R04_03_04_SaturationDegree.FiniteChartRank
import Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.R04_03_04_SaturationDegree.PinnedSectionsFrame
import Q1.Tools.LinearAlgebra.BasisExtraction

/-!
# Generic rank of the section chart

For a degree-bounded section frame, the maximum fibre dimension over the whole
projective line (the affine chart together with the infinity chart) equals the
normal rank of the affine polynomial matrix.  This is 04.03.04 Claim 3.4 under
the explicit frame-degree hypotheses.
-/

namespace Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.SaturationDegree

open Matrix Polynomial

open scoped Cardinal

open Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.PrefixCriterion
open Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.AllowedSections
open Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.MatrixPencilRank
open Q1.Section02_FeasibilityCertificates.Subsection03_Certificates.ZeroFreeRows

private theorem pointwiseMaxRank_eq_of_pointwise_eq {X : Type*} [Nonempty X] {W : Type*}
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {V V' : X → ℕ → Submodule ℂ W} {e f : ℕ}
    (h : ∀ x, V x e = V' x f) :
    pointwiseMaxRank V e = pointwiseMaxRank V' f := by
  classical
  have hV := pointwiseMaxRank_spec V e
  have hW := pointwiseMaxRank_spec V' f
  apply le_antisymm
  · obtain ⟨x, hx⟩ := hV.1
    rw [← hx]
    have hle := hW.2 x
    rw [← h x] at hle
    exact hle
  · obtain ⟨x, hx⟩ := hW.1
    rw [← hx]
    have hle := hV.2 x
    rw [h x] at hle
    exact hle

/-- The infinity chart has rank at most the normal rank of the affine frame. -/
theorem rank_rightBlockSectionEval_none_le_normalRank {rows cols : ℕ}
    (a : Fin rows → ℕ) (e : ℕ) (M : Matrix (Fin rows) (Fin cols) (Polynomial ℂ))
    (hdegree : ∀ i j, (M i j).natDegree ≤ a i - e)
    (hzero : ∀ i j, a i < e → M i j = 0) :
    (rightBlockSectionEval a e M none).rank ≤ Q1.Tools.NormalRank.normalRank M := by
  classical
  let R : Matrix (Fin rows) (Fin cols) (Polynomial ℂ) :=
    rightBlockSectionReciprocal a e M
  let r := (R.map (Polynomial.eval 0)).rank
  have hAeq : rightBlockSectionEval a e M none = R.map (Polynomial.eval 0) := by
    dsimp [R]
    exact (rightBlockSectionReciprocal_eval_zero a e M).symm
  rw [hAeq]
  change r ≤ Q1.Tools.NormalRank.normalRank M
  obtain ⟨ρ, κ, _, _, hdetA⟩ :=
    exists_det_submatrix_ne_zero_of_rank (R.map (Polynomial.eval 0)) (ω := r) rfl
  let f : Polynomial ℂ := (R.submatrix ρ κ).det
  have hfEval0 : f.eval 0 = ((R.map (Polynomial.eval 0)).submatrix ρ κ).det := by
    simpa [f, maximalMinor] using eval_maximalMinor R ρ κ 0
  have hf0 : f.eval 0 ≠ 0 := by
    rw [hfEval0]
    exact hdetA
  have hf : f ≠ 0 := by
    intro hzeroF
    apply hf0
    simp [hzeroF]
  let g : Polynomial ℂ := Polynomial.X * f
  have hg : g ≠ 0 := by
    dsimp [g]
    exact mul_ne_zero Polynomial.X_ne_zero hf
  have hcard : (g.natDegree : Cardinal) < #ℂ := by
    rw [Cardinal.mk_complex]
    exact Cardinal.natCast_lt_aleph0.trans Cardinal.aleph0_lt_continuum
  obtain ⟨z, hgz⟩ :=
    Polynomial.exists_eval_ne_zero_of_natDegree_lt_card g hg hcard
  have hgz' : z * f.eval z ≠ 0 := by
    simpa [g] using hgz
  have hz : z ≠ 0 := left_ne_zero_of_mul hgz'
  have hfz : f.eval z ≠ 0 := right_ne_zero_of_mul hgz'
  have hfzR : ((R.map (Polynomial.eval z)).submatrix ρ κ).det ≠ 0 := by
    have hEval : f.eval z = ((R.map (Polynomial.eval z)).submatrix ρ κ).det := by
      simpa [f, maximalMinor] using eval_maximalMinor R ρ κ z
    rwa [hEval] at hfz
  have hscale (I : Fin rows) (J : Fin cols) :
      (M.map (Polynomial.eval z⁻¹)) I J =
        (z⁻¹) ^ (a I - e) * (R.map (Polynomial.eval z)) I J := by
    by_cases hi : e ≤ a I
    · have h := rightBlockSection_chart_overlap a e M hdegree hzero z⁻¹ (inv_ne_zero hz) I J
      simpa [R, rightBlockSectionEval, Matrix.map_apply, inv_inv, mul_comm] using h.symm
    · have hMIJ : M I J = 0 := hzero I J (Nat.lt_of_not_ge hi)
      simp [R, Matrix.map_apply, rightBlockSectionReciprocal, hi, hMIJ]
  let Ds : Matrix (Fin r) (Fin r) ℂ :=
    diagonal (fun i => (z⁻¹) ^ (a (ρ i) - e))
  have hsubeq : (M.map (Polynomial.eval z⁻¹)).submatrix ρ κ =
      Ds * (R.map (Polynomial.eval z)).submatrix ρ κ := by
    ext i j
    have h := hscale (ρ i) (κ j)
    simpa [Ds, Matrix.diagonal_apply, Matrix.submatrix_apply, Matrix.mul_apply, mul_comm] using h
  have hdetM : ((M.map (Polynomial.eval z⁻¹)).submatrix ρ κ).det ≠ 0 := by
    rw [hsubeq, Matrix.det_mul, Matrix.det_diagonal]
    apply mul_ne_zero
    · apply Finset.prod_ne_zero_iff.mpr
      intro i _
      exact pow_ne_zero _ (inv_ne_zero hz)
    · exact hfzR
  have hrank_ge : r ≤ (M.map (Polynomial.eval z⁻¹)).rank :=
    rank_le_of_det_maximalMinor_ne_zero (M.map (Polynomial.eval z⁻¹)) ρ κ hdetM
  have hrank_le : (M.map (Polynomial.eval z⁻¹)).rank ≤ Q1.Tools.NormalRank.normalRank M := by
    simpa [pointRank] using rank_eval_le_normalRank M z⁻¹
  exact hrank_ge.trans hrank_le

/-- The fibres of the section chart on the whole projective line. -/
noncomputable def sectionChartFibers {rows cols : ℕ}
    (a : Fin rows → ℕ) (e : ℕ) (M : Matrix (Fin rows) (Fin cols) (Polynomial ℂ)) :
    Option ℂ → ℕ → Submodule ℂ (Fin rows → ℂ) :=
  fun x _ => Submodule.span ℂ (Set.range (rightBlockSectionEval a e M x).col)

/-- Under the frame-degree hypotheses, the maximum fibre dimension over the
whole projective line equals the normal rank of the affine matrix. -/
theorem pointwiseMaxRank_sectionChart_eq_normalRank {rows cols : ℕ}
    (a : Fin rows → ℕ) (e : ℕ) (M : Matrix (Fin rows) (Fin cols) (Polynomial ℂ))
    (hdegree : ∀ i j, (M i j).natDegree ≤ a i - e)
    (hzero : ∀ i j, a i < e → M i j = 0) :
    pointwiseMaxRank (sectionChartFibers a e M) 0 =
      Q1.Tools.NormalRank.normalRank M := by
  classical
  let V := sectionChartFibers a e M
  have hspec := pointwiseMaxRank_spec V 0
  have hrank (x : Option ℂ) :
      Module.finrank ℂ (V x 0) = (rightBlockSectionEval a e M x).rank := by
    dsimp [V, sectionChartFibers]
    exact (Matrix.rank_eq_finrank_span_cols _).symm
  have hle : pointwiseMaxRank V 0 ≤ Q1.Tools.NormalRank.normalRank M := by
    obtain ⟨x, hx⟩ := hspec.1
    rw [← hx]
    rw [hrank x]
    cases x with
    | some z =>
        simpa [pointRank, rightBlockSectionEval] using rank_eval_le_normalRank M z
    | none =>
        exact rank_rightBlockSectionEval_none_le_normalRank a e M hdegree hzero
  have hge : Q1.Tools.NormalRank.normalRank M ≤ pointwiseMaxRank V 0 := by
    rw [← pointwiseMaxRank_finiteChart_eq_normalRank M]
    obtain ⟨z, hz⟩ := (pointwiseMaxRank_spec (finiteChartFibers M) 0).1
    rw [← hz]
    change Module.finrank ℂ (V (some z) 0) ≤ pointwiseMaxRank V 0
    exact hspec.2 (some z)
  exact le_antisymm hle hge

/-- For any degree-bounded frame whose evaluated column spans are the allowed
section spaces, the normal rank equals the pointwise maximum dimension. -/
theorem pointwiseMaxRank_allowedSectionFamily_eq_normalRank_of_frame {rows : ℕ}
    (a : Fin rows → ℕ) (P : Submodule ℂ (Fin rows → Polynomial ℂ)) (e : ℕ)
    {cols : ℕ} (M : Matrix (Fin rows) (Fin cols) (Polynomial ℂ))
    (hdegree : ∀ i j, (M i j).natDegree ≤ a i - e)
    (hzero : ∀ i j, a i < e → M i j = 0)
    (hspan : ∀ x : Option ℂ, Submodule.span ℂ (Set.range (rightBlockSectionEval a e M x).col) =
      (pinnedSectionSpace a P e).map (pinnedEvaluation a e x)) :
    pointwiseMaxRank (allowedSectionFamily a P) e =
      Q1.Tools.NormalRank.normalRank M := by
  classical
  have hpoint : ∀ x : Option ℂ,
      allowedSectionFamily a P x e = sectionChartFibers a e M x 0 := by
    intro x
    dsimp [allowedSectionFamily, sectionChartFibers]
    exact (hspan x).symm
  calc
    pointwiseMaxRank (allowedSectionFamily a P) e
        = pointwiseMaxRank (sectionChartFibers a e M) 0 :=
          pointwiseMaxRank_eq_of_pointwise_eq hpoint
    _ = Q1.Tools.NormalRank.normalRank M :=
          pointwiseMaxRank_sectionChart_eq_normalRank a e M hdegree hzero

/-- The allowed-section version of Claim 3.4: one can choose a section frame
whose affine matrix has normal rank equal to the maximum pointwise dimension
of the allowed-section spaces over the whole projective line. -/
theorem exists_allowedSectionChart_pointwiseMaxRank_eq_normalRank {rows : ℕ}
    (a : Fin rows → ℕ) (P : Submodule ℂ (Fin rows → Polynomial ℂ)) (e : ℕ) :
    ∃ cols : ℕ, ∃ M : Matrix (Fin rows) (Fin cols) (Polynomial ℂ),
      (∀ i j, (M i j).natDegree ≤ a i - e) ∧
      (∀ i j, a i < e → M i j = 0) ∧
      (∀ x : Option ℂ, Submodule.span ℂ (Set.range (rightBlockSectionEval a e M x).col) =
        (pinnedSectionSpace a P e).map (pinnedEvaluation a e x)) ∧
      pointwiseMaxRank (allowedSectionFamily a P) e =
        Q1.Tools.NormalRank.normalRank M := by
  classical
  obtain ⟨cols, M, hdeg, hzero, hspan⟩ :=
    exists_pinned_section_frame (F := ℂ) a P e
  exact ⟨cols, M, hdeg, hzero, hspan,
    pointwiseMaxRank_allowedSectionFamily_eq_normalRank_of_frame a P e M hdeg hzero hspan⟩

/-- From a matrix of normal rank `g`, select `g` columns that are linearly
independent over the rational function field. -/
theorem exists_columnFrame_of_normalRank_eq {rows cols g : ℕ}
    (M : Matrix (Fin rows) (Fin cols) (Polynomial ℂ))
    (hrank : Q1.Tools.NormalRank.normalRank M = g) :
    ∃ κ : Fin g → Fin cols, Function.Injective κ ∧
      LinearIndependent (FractionRing ℂ[X])
        ((M.submatrix id κ).map (algebraMap ℂ[X] (FractionRing ℂ[X]))).col := by
  classical
  let B : Matrix (Fin rows) (Fin cols) (FractionRing ℂ[X]) :=
    M.map (algebraMap ℂ[X] (FractionRing ℂ[X]))
  have hB : B.rank = g := hrank
  have hfin : Module.finrank (FractionRing ℂ[X])
      (Submodule.span (FractionRing ℂ[X]) (Set.range B.col)) = g := by
    rw [← Matrix.rank_eq_finrank_span_cols]
    exact hB
  obtain ⟨κ, hκ, hLI⟩ :=
    Q1.Tools.LinearAlgebra.ZeroFreeRows.exists_injective_linearIndependent
      (v := B.col) hfin
  refine ⟨κ, hκ, ?_⟩
  have hmap : (M.submatrix id κ).map (algebraMap ℂ[X] (FractionRing ℂ[X])) =
      B.submatrix id κ := by
    ext i j
    rfl
  rw [hmap]
  have hcol : (B.submatrix id κ).col = B.col ∘ κ := by
    funext j i
    rfl
  rw [hcol]
  exact hLI

end Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.SaturationDegree
