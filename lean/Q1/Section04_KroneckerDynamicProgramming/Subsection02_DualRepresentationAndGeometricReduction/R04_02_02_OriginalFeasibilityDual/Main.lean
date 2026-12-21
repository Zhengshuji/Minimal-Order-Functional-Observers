import Mathlib
import Q1.Section04_KroneckerDynamicProgramming.Subsection02_DualRepresentationAndGeometricReduction.R04_02_01_LineBundlesAndDuality.Main
import Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm.Auxiliary

/-! 04.02.02 的零化子与对偶范围接口；由旧 06.01.02 抽象线性代数部分迁入。 -/

namespace Q1.Section04_KroneckerDynamicProgramming.Subsection02_DualRepresentationAndGeometricReduction.OriginalFeasibilityDual

open Module
open Q1.Section04_KroneckerDynamicProgramming.Subsection02_DualRepresentationAndGeometricReduction.LineBundlesAndDuality
open Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm

theorem finrank_dualAnnihilator {K : Type*} [Field K] {E : Type*} [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] (M : Submodule K E) :
    finrank K M.dualAnnihilator = finrank K E - finrank K M := by
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq M
  omega

theorem le_dualAnnihilator_iff {K : Type*} [Field K] {E : Type*} [AddCommGroup E]
    [Module K E] (W₀ : Submodule K (Module.Dual K E)) (M : Submodule K E) :
    W₀ ≤ M.dualAnnihilator ↔ M ≤ W₀.dualCoannihilator :=
  Submodule.le_dualAnnihilator_iff_le_dualCoannihilator (U := W₀) (V := M)

theorem dim_dualAnnihilator_section (a es : List ℕ)
    (M : Submodule ℚ (Fin (sectionDimension a) → ℚ))
    (hM : finrank ℚ M = sectionDimension es) :
    finrank ℚ M.dualAnnihilator = (a.sum + a.length) - sectionDimension es := by
  rw [finrank_dualAnnihilator, hM, sectionDimension_eq_sum_add_length]
  simp

/-- In a finite-dimensional space, the double annihilator of a subspace is
the subspace itself. -/
theorem dualAnnihilator_dualCoannihilator_eq {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] (D : Submodule K V) :
    D.dualAnnihilator.dualCoannihilator = D :=
  _root_.Subspace.dualAnnihilator_dualCoannihilator_eq

/-- The double annihilator of a subspace of the dual is the subspace itself,
in the finite-dimensional case. -/
theorem dualCoannihilator_dualAnnihilator_eq {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (B : Submodule K (Module.Dual K V)) :
    B.dualCoannihilator.dualAnnihilator = B :=
  _root_.Subspace.dualCoannihilator_dualAnnihilator_eq

/-- 满射的对偶像等于核的零化子。 -/
theorem range_dualMap_eq_dualAnnihilator_ker {K : Type*} [Field K]
    {E : Type*} [AddCommGroup E] [Module K E]
    {F : Type*} [AddCommGroup F] [Module K F]
    (q : E →ₗ[K] F) (hq : Function.Surjective q) :
    q.dualMap.range = q.ker.dualAnnihilator :=
  LinearMap.range_dualMap_eq_dualAnnihilator_ker_of_surjective q hq

/-- 对偶像的维数 = `dim E − dim ker q`，与 `finrank_section_quotient` 同一恒等式。 -/
theorem finrank_range_dualMap_eq {K : Type*} [Field K]
    {E : Type*} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    {F : Type*} [AddCommGroup F] [Module K F]
    (q : E →ₗ[K] F) (hq : Function.Surjective q) :
    finrank K q.dualMap.range = finrank K E - finrank K q.ker := by
  rw [range_dualMap_eq_dualAnnihilator_ker q hq, finrank_dualAnnihilator]

/-- The two feasibility conditions in pair-space terms: the second projection
lies in the first, and every `π_λ` has the same dimension as `π₁`. -/
def FeasibleProjection (K : Type*) [Field K] (F : Type*) [AddCommGroup F] [Module K F]
    (W : Submodule K (F × F)) : Prop :=
  pi2 W ≤ pi1 W ∧ ∀ lam : K, finrank K ↥(piLam lam W) = finrank K ↥(pi1 W)

/-- Projective projection at a finite slope or at infinity (`none`). -/
def projectiveProjection (K : Type*) [Field K] (F : Type*) [AddCommGroup F] [Module K F] :
    Option K → Submodule K (F × F) → Submodule K F
  | none, W => pi1 W
  | some lam, W => piLam lam W

/-- The linear map underlying a projective projection. -/
def projectiveLinearProjection (K : Type*) [Field K] (F : Type*) [AddCommGroup F] [Module K F] :
    Option K → (F × F) →ₗ[K] F
  | none => LinearMap.fst K F F
  | some lam => lam • LinearMap.fst K F F - LinearMap.snd K F F

@[simp] theorem projectiveProjection_eq_map (K : Type*) [Field K] (F : Type*)
    [AddCommGroup F] [Module K F] (μ : Option K) (W : Submodule K (F × F)) :
    projectiveProjection K F μ W = W.map (projectiveLinearProjection K F μ) := by
  cases μ <;> rfl

@[simp] theorem projectiveLinearProjection_none (K : Type*) [Field K] (F : Type*)
    [AddCommGroup F] [Module K F] :
    projectiveLinearProjection K F none = LinearMap.fst K F F := rfl

/-- The dual of a finite-slope projective projection is the corresponding
linear combination of the duals of the first and second projections. -/
theorem dualMap_projectiveLinearProjection_some (K : Type*) [Field K] (F : Type*)
    [AddCommGroup F] [Module K F] (lam : K) :
    (projectiveLinearProjection K F (some lam)).dualMap =
      lam • (LinearMap.fst K F F).dualMap - (LinearMap.snd K F F).dualMap := by
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro v
  rcases v with ⟨a, b⟩
  simp [projectiveLinearProjection, LinearMap.dualMap_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul]

/-- In the finite-dimensional pair-space model, feasibility is equivalent to
all projective projections being equal to the first projection. -/
theorem feasible_iff_forall_finite_projectiveProjection_eq {K : Type*} [Field K]
    {F : Type*} [AddCommGroup F] [Module K F] [FiniteDimensional K F]
    (W : Submodule K (F × F)) :
    FeasibleProjection K F W ↔ ∀ lam : K, piLam lam W = pi1 W := by
  constructor
  · rintro ⟨hle, hdim⟩ lam
    have h0 : finrank K ↥(piLam (0 : K) W) = finrank K ↥(pi1 W) := hdim 0
    rw [piLam_zero] at h0
    have hpi21 : pi2 W = pi1 W := Submodule.eq_of_le_of_finrank_eq hle h0
    have hsub : piLam lam W ≤ pi1 W := by
      rw [piLam, pi1]
      rw [Submodule.map_le_iff_le_comap]
      intro w hw
      have hx : LinearMap.fst K F F w ∈ pi1 W := by
        rw [pi1]
        exact Submodule.mem_map.mpr ⟨w, hw, rfl⟩
      have hy2 : LinearMap.snd K F F w ∈ pi2 W := by
        rw [pi2]
        exact Submodule.mem_map.mpr ⟨w, hw, rfl⟩
      have hy : LinearMap.snd K F F w ∈ pi1 W := hpi21 ▸ hy2
      have hmem : lam • LinearMap.fst K F F w - LinearMap.snd K F F w ∈ pi1 W :=
        (pi1 W).sub_mem ((pi1 W).smul_mem lam hx) hy
      exact hmem
    exact Submodule.eq_of_le_of_finrank_eq hsub (hdim lam)
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← h 0, piLam_zero]
    · intro lam
      rw [h lam]

/-- The projective-projection form of the feasibility condition, including
the value at infinity. -/
theorem feasible_iff_forall_projectiveProjection_eq {K : Type*} [Field K]
    {F : Type*} [AddCommGroup F] [Module K F] [FiniteDimensional K F]
    (W : Submodule K (F × F)) :
    FeasibleProjection K F W ↔
      ∀ μ : Option K, projectiveProjection K F μ W = pi1 W := by
  rw [feasible_iff_forall_finite_projectiveProjection_eq]
  constructor
  · intro h μ
    cases μ with
    | none => rfl
    | some lam => exact h lam
  · intro h lam
    exact h (some lam)

/-- Preimage of an annihilator under a dual map is the annihilator of the
image. -/
theorem comap_dualMap_dualAnnihilator {K : Type*} [Field K] {V U : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
    (f : V →ₗ[K] U) (W : Submodule K V) :
    Submodule.comap f.dualMap W.dualAnnihilator = (W.map f).dualAnnihilator := by
  ext φ
  simp only [Submodule.mem_comap, Submodule.mem_dualAnnihilator, LinearMap.dualMap_apply]
  constructor
  · intro h y hy
    rw [Submodule.mem_map] at hy
    rcases hy with ⟨w, hw, rfl⟩
    exact h w hw
  · intro h w hw
    exact h (f w) (Submodule.mem_map.mpr ⟨w, hw, rfl⟩)

/-- Theorem 3.7 in the finite-dimensional pair-space model: the prescribed
row condition and the two rank conditions are equivalent to the annihilator
inclusion and the dual-map preimage identities. -/
theorem feasible_iff_dualAnnihilator_conditions {K : Type*} [Field K]
    {F : Type*} [AddCommGroup F] [Module K F] [FiniteDimensional K F]
    (Wmax W0 W : Submodule K (F × F)) (hW0 : W0 ≤ Wmax) (hW : W ≤ Wmax) :
    (W0 ≤ W ∧ FeasibleProjection K F W) ↔
      (W.comap Wmax.subtype).dualAnnihilator ≤
          (W0.comap Wmax.subtype).dualAnnihilator ∧
        ∀ μ : Option K,
          Submodule.comap
              (((projectiveLinearProjection K F μ).comp Wmax.subtype).dualMap)
              (W.comap Wmax.subtype).dualAnnihilator =
            (pi1 W).dualAnnihilator := by
  constructor
  · rintro ⟨hW0W, hfeas⟩
    have hcomap : W0.comap Wmax.subtype ≤ W.comap Wmax.subtype :=
      Submodule.comap_mono hW0W
    refine ⟨(Subspace.dualAnnihilator_le_dualAnnihilator_iff).mpr hcomap, ?_⟩
    intro μ
    have hμ := (feasible_iff_forall_projectiveProjection_eq W).mp hfeas μ
    have hmap : (W.comap Wmax.subtype).map
        ((projectiveLinearProjection K F μ).comp Wmax.subtype) =
          projectiveProjection K F μ W := by
      rw [Submodule.map_comp, Submodule.map_comap_subtype, inf_of_le_right hW,
        projectiveProjection_eq_map]
    calc
      Submodule.comap
          (((projectiveLinearProjection K F μ).comp Wmax.subtype).dualMap)
          (W.comap Wmax.subtype).dualAnnihilator
          = ((W.comap Wmax.subtype).map
              ((projectiveLinearProjection K F μ).comp Wmax.subtype)).dualAnnihilator :=
            comap_dualMap_dualAnnihilator _ (W.comap Wmax.subtype)
      _ = (projectiveProjection K F μ W).dualAnnihilator := by rw [hmap]
      _ = (pi1 W).dualAnnihilator := by rw [hμ]
  · rintro ⟨hB, hM⟩
    have hcomap : W0.comap Wmax.subtype ≤ W.comap Wmax.subtype :=
      (Subspace.dualAnnihilator_le_dualAnnihilator_iff).mp hB
    have hW0W : W0 ≤ W := by
      intro x hx
      have hxWmax : x ∈ Wmax := hW0 hx
      let x' : Wmax := ⟨x, hxWmax⟩
      have hx' : x' ∈ W0.comap Wmax.subtype := by
        show Wmax.subtype x' ∈ W0
        simpa using hx
      have hxW' : x' ∈ W.comap Wmax.subtype := hcomap hx'
      show x ∈ W
      simpa using hxW'
    refine ⟨hW0W, ?_⟩
    apply (feasible_iff_forall_projectiveProjection_eq W).mpr
    intro μ
    have hAnn := hM μ
    rw [comap_dualMap_dualAnnihilator
        ((projectiveLinearProjection K F μ).comp Wmax.subtype)
        (W.comap Wmax.subtype)] at hAnn
    have hmap : (W.comap Wmax.subtype).map
        ((projectiveLinearProjection K F μ).comp Wmax.subtype) =
          projectiveProjection K F μ W := by
      rw [Submodule.map_comp, Submodule.map_comap_subtype, inf_of_le_right hW,
        projectiveProjection_eq_map]
    rw [hmap] at hAnn
    exact (Subspace.dualAnnihilator_inj).mp hAnn

end Q1.Section04_KroneckerDynamicProgramming.Subsection02_DualRepresentationAndGeometricReduction.OriginalFeasibilityDual
