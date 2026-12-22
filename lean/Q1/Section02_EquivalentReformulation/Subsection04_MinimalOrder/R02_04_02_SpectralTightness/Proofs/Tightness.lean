import Q1.Section02_EquivalentReformulation.Subsection04_MinimalOrder.R02_04_02_SpectralTightness.Statements
import Q1.Section02_EquivalentReformulation.Subsection04_MinimalOrder.R02_04_02_SpectralTightness.Internal.Auxiliary

/-! R02_04_02_SpectralTightness 的正文证明（Tightness）。 -/

namespace Q1.Section02_EquivalentReformulation.Subsection04_MinimalOrder.SpectralTightness

open Module Matrix
open Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm
open Q1.Tools.LinearAlgebra.Subsection03_Projections.StructureBound
open Q1.Tools
open Q1.Tools.Complexification
open Q1.Section02_EquivalentReformulation.Tools.GraphExpansion
open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel
open Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.QuotientFreeRows
variable {K : Type*} [Field K]

theorem graphSubspace_eq_graphMap_range {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : E →ₗ[ℝ] E) (b : E) :
    graphSubspace G b = (graphMap G b).range := by
  apply le_antisymm
  · rw [graphSubspace, Submodule.span_le]
    rintro x ⟨p, rfl⟩
    exact ⟨p, rfl⟩
  · intro x hx
    rw [graphSubspace]
    rcases hx with ⟨p, rfl⟩
    exact Submodule.subset_span ⟨p, rfl⟩

example : graphSubspace_eq_graphMap_range_statement := @graphSubspace_eq_graphMap_range

section ComplexSpectral

variable {F : Type*} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]

local instance (priority := 10000) instProdModule : Module ℂ (F × F) := Prod.instModule

/-- 02.04.02.2：谱下界（复形式）。 -/
theorem spectral_extension_lower_bound {W0 W : Submodule ℂ (F × F)}
    (hne : W0 ≠ ⊥) (hsub : W0 ≤ W)
    (hle : pi2 (K := ℂ) W ≤ pi1 (K := ℂ) W)
    (hspec : ∀ z : ℂ, Module.finrank ℂ ↥(piLam (K := ℂ) z W) =
      Module.finrank ℂ ↥(pi1 (K := ℂ) W)) :
    Module.finrank ℂ ↥(pi1 (K := ℂ) W0 ⊔ pi2 (K := ℂ) W0) + 1 -
        Module.finrank ℂ ↥W0 ≤
      Module.finrank ℂ ↥W - Module.finrank ℂ ↥W0 :=
  Q1.Section02_EquivalentReformulation.Tools.SpectralLowerBound.spectral_extension_lower_bound_complex
    hne hsub hle hspec

example : spectral_extension_lower_bound_statement := @spectral_extension_lower_bound

end ComplexSpectral

section RealProjectionTightness
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

local instance (priority := 10000) :
    Module ℂ (Complexification E × Complexification E) := Prod.instModule
theorem tight_iff_projection_dim {W0 T : Submodule ℝ (E × E)}
    (hne : W0 ≠ ⊥)
    (hpos : 0 < Module.finrank ℝ ↥(pi1 W0 ⊔ pi2 W0) + 1 - Module.finrank ℝ ↥W0) :
    IsLeast {t : ℕ | ∃ W, FeasiblePairSpace W0 T W ∧
        t = Module.finrank ℝ ↥W - Module.finrank ℝ ↥W0}
      (Module.finrank ℝ ↥(pi1 W0 ⊔ pi2 W0) + 1 - Module.finrank ℝ ↥W0) ↔
    ∃ W, FeasiblePairSpace W0 T W ∧
      pi1 W = pi1 W0 ⊔ pi2 W0 ∧
      pi2 W = pi1 W0 ⊔ pi2 W0 ∧
      Module.finrank ℝ ↥W = Module.finrank ℝ ↥(pi1 W0 ⊔ pi2 W0) + 1 ∧
      ∀ z : ℂ, Module.finrank ℂ ↥(piLam z (pairComplex W)) =
        Module.finrank ℝ ↥(pi1 W0 ⊔ pi2 W0) := by
  classical
  constructor
  · intro hleast
    obtain ⟨W, hf, ht⟩ := hleast.1
    rcases hf with ⟨hsub, hT, hle, hspec⟩
    have hlow :=
      Q1.Section02_EquivalentReformulation.Tools.SpectralLowerBound.spectral_extension_lower_bound
        hne hsub hle hspec
    have hs0lt : Module.finrank ℝ ↥W0 <
        Module.finrank ℝ ↥(pi1 W0 ⊔ pi2 W0) + 1 := by omega
    have hdim : Module.finrank ℝ ↥W =
        Module.finrank ℝ ↥(pi1 W0 ⊔ pi2 W0) + 1 := by
      have hs0leW := Submodule.finrank_mono hsub
      omega
    have hEleq : pi1 W0 ⊔ pi2 W0 ≤ pi1 W := by
      refine sup_le (Submodule.map_mono hsub) ?_
      exact (Submodule.map_mono hsub).trans hle
    have hωpos : 0 < Module.finrank ℝ ↥(pi1 W) := by
      by_contra hnot
      have hωzero : Module.finrank ℝ ↥(pi1 W) = 0 := Nat.eq_zero_of_not_pos hnot
      have hpi1bot : pi1 W = ⊥ := Submodule.finrank_eq_zero.mp hωzero
      have hpi2bot : pi2 W = ⊥ := le_bot_iff.mp (hle.trans (le_of_eq hpi1bot))
      have hWbot : W = ⊥ := by
        apply le_bot_iff.mp
        intro p hp
        have h1 : p.1 ∈ pi1 W := ⟨p, hp, rfl⟩
        have h2 : p.2 ∈ pi2 W := ⟨p, hp, rfl⟩
        rw [hpi1bot] at h1
        rw [hpi2bot] at h2
        have h1' : p.1 = 0 := by simpa using h1
        have h2' : p.2 = 0 := by simpa using h2
        rw [Submodule.mem_bot]
        ext <;> assumption
      have hW0bot : W0 = ⊥ := by
        apply le_bot_iff.mp
        exact hsub.trans (le_of_eq hWbot)
      exact hne hW0bot
    have hb := Q1.Tools.LinearAlgebra.Subsection03_Projections.StructureBound.real_structure_bound
      hle hωpos hspec
    have hωeq : Module.finrank ℝ ↥(pi1 W) =
        Module.finrank ℝ ↥(pi1 W0 ⊔ pi2 W0) := by
      have hEledim := Submodule.finrank_mono hEleq
      omega
    have hpi1eq : pi1 W = pi1 W0 ⊔ pi2 W0 :=
      Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm.eq_of_le_of_finrank_eq
        hEleq hωeq.symm
    have hspec0 := hspec 0
    rw [piLam_zero] at hspec0
    have hdim2C : Module.finrank ℂ ↥(pi2 (K := ℂ) (pairComplex W)) =
        Module.finrank ℂ ↥(pi1 (K := ℂ) (pairComplex W)) := hspec0
    have hdim2R : Module.finrank ℝ ↥(pi2 W) = Module.finrank ℝ ↥(pi1 W) := by
      have h2 : Module.finrank ℂ ↥(pi2 (K := ℂ) (pairComplex W)) =
          Module.finrank ℝ ↥(pi2 W) := by
        rw [pi2_pairComplex, Q1.Tools.Complexification.finrank_complexifySubmodule]
      have h1 : Module.finrank ℂ ↥(pi1 (K := ℂ) (pairComplex W)) =
          Module.finrank ℝ ↥(pi1 W) := by
        rw [pi1_pairComplex, Q1.Tools.Complexification.finrank_complexifySubmodule]
      rw [h2, h1] at hdim2C
      exact hdim2C
    have hpi2eq : pi1 W = pi2 W := pi1_eq_pi2_of_le_of_finrank_eq hle hdim2R
    have hpi2 : pi2 W = pi1 W0 ⊔ pi2 W0 := by
      rw [← hpi1eq]
      exact hpi2eq.symm
    have hspecE : ∀ z : ℂ, Module.finrank ℂ ↥(piLam z (pairComplex W)) =
        Module.finrank ℝ ↥(pi1 W0 ⊔ pi2 W0) := by
      intro z
      have hz := hspec z
      rw [pi1_pairComplex, finrank_complexifySubmodule] at hz
      rw [hz, ← hpi1eq]
    refine ⟨W, ⟨hsub, hT, hle, hspec⟩, hpi1eq, hpi2, hdim, hspecE⟩
  · rintro ⟨W, hf, hpi1, hpi2, hdim, hspecE⟩
    rcases hf with ⟨hsub, hT, hle, hspec⟩
    constructor
    · refine ⟨W, ⟨hsub, hT, hle, hspec⟩, ?_⟩
      omega
    · rintro t ⟨V, hV, rfl⟩
      rcases hV with ⟨hV0, hVT, hVle, hVspec⟩
      have hlow :=
        Q1.Section02_EquivalentReformulation.Tools.SpectralLowerBound.spectral_extension_lower_bound
          hne hV0 hVle hVspec
      omega

example : tight_iff_projection_dim_statement := @tight_iff_projection_dim

theorem spectral_extension_bounds {W0 W : Submodule ℝ (E × E)}
    (hne : W0 ≠ ⊥) (hsub : W0 ≤ W)
    (hle : pi2 (K := ℝ) W ≤ pi1 (K := ℝ) W)
    (hspec : ∀ z : ℂ, Module.finrank ℂ ↥(piLam z (pairComplex W)) =
      Module.finrank ℂ ↥(pi1 (pairComplex W))) :
    Module.finrank ℝ ↥(pi1 (K := ℝ) W0 ⊔ pi2 (K := ℝ) W0) ≤
        Module.finrank ℝ ↥(pi1 (K := ℝ) W) ∧
      Module.finrank ℝ ↥(pi1 (K := ℝ) W) <
        Module.finrank ℝ ↥W0 + (Module.finrank ℝ ↥W - Module.finrank ℝ ↥W0) :=
  Q1.Section02_EquivalentReformulation.Tools.SpectralLowerBound.spectral_extension_bounds
    (F := E) hne hsub hle hspec

example : spectral_extension_bounds_statement := @spectral_extension_bounds

theorem tight_graph_iff (W0 T : Submodule ℝ (E × E))
    (hW0 : W0 ≠ ⊥)
    (hpos : 0 < Module.finrank ℝ ↥(pi1 W0 ⊔ pi2 W0) + 1 - Module.finrank ℝ ↥W0) :
    IsLeast {t : ℕ | ∃ W, FeasiblePairSpace W0 T W ∧
        t = Module.finrank ℝ ↥W - Module.finrank ℝ ↥W0}
      (Module.finrank ℝ ↥(pi1 W0 ⊔ pi2 W0) + 1 - Module.finrank ℝ ↥W0) ↔
    ∃ (G : ↥(pi1 W0 ⊔ pi2 W0) →ₗ[ℝ] ↥(pi1 W0 ⊔ pi2 W0))
      (b : ↥(pi1 W0 ⊔ pi2 W0)), b ≠ 0 ∧
      FeasiblePairSpace W0 T
        ((graphMap G b).range.map
          (LinearMap.prodMap (pi1 W0 ⊔ pi2 W0).subtype (pi1 W0 ⊔ pi2 W0).subtype)) := by
  classical
  let U : Submodule ℝ E := pi1 W0 ⊔ pi2 W0
  have hiff := tight_iff_projection_dim (E := E) (W0 := W0) (T := T) hW0 hpos
  constructor
  · intro hleast
    rcases hiff.mp hleast with ⟨W, hf, hpi1, hpi2, hdim, hspec⟩
    have hdimU : Module.finrank ℝ ↥W = Module.finrank ℝ ↥U + 1 := by
      simpa [U, hpi1, hpi2] using hdim
    have hpi1U : pi1 W = U := by simpa [U] using hpi1
    have hpi2U : pi2 W = U := by simpa [U] using hpi2
    obtain ⟨G, b, hb, hgr⟩ := exists_graphMap_of_projection U W hpi1U hpi2U hdimU
    refine ⟨G, b, hb, ?_⟩
    rw [hgr]
    exact hf
  · rintro ⟨G, b, hb, hf⟩
    let Wg : Submodule ℝ (E × E) :=
      (graphMap G b).range.map (LinearMap.prodMap U.subtype U.subtype)
    have hfW : FeasiblePairSpace W0 T Wg := hf
    let φ : U × U →ₗ[ℝ] E × E := LinearMap.prodMap U.subtype U.subtype
    have hφinj : Function.Injective φ := by
      intro a b h
      simp only [φ, LinearMap.prodMap_apply, Prod.mk.injEq] at h
      exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
    have hpi1graph : pi1 (graphMap G b).range = ⊤ := pi1_graphMap_range G b
    have hpi1map : pi1 Wg = (pi1 (graphMap G b).range).map U.subtype := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        rcases hp with ⟨q, hq, rfl⟩
        exact ⟨q.1, ⟨q, hq, rfl⟩, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        rcases hu with ⟨q, hq, rfl⟩
        exact ⟨LinearMap.prodMap U.subtype U.subtype q, ⟨q, hq, rfl⟩, rfl⟩
    have hpi1 : pi1 Wg = U := by
      rw [hpi1map, hpi1graph, Submodule.map_top]
      exact Submodule.range_subtype U
    have hspec0 := hfW.2.2.2 0
    rw [piLam_zero] at hspec0
    have hdim2C : Module.finrank ℂ ↥(pi2 (K := ℂ) (pairComplex Wg)) =
        Module.finrank ℂ ↥(pi1 (K := ℂ) (pairComplex Wg)) := hspec0
    have hdim2R : Module.finrank ℝ ↥(pi2 Wg) = Module.finrank ℝ ↥(pi1 Wg) := by
      have h2 : Module.finrank ℂ ↥(pi2 (K := ℂ) (pairComplex Wg)) =
          Module.finrank ℝ ↥(pi2 Wg) := by
        rw [pi2_pairComplex, Q1.Tools.Complexification.finrank_complexifySubmodule]
      have h1 : Module.finrank ℂ ↥(pi1 (K := ℂ) (pairComplex Wg)) =
          Module.finrank ℝ ↥(pi1 Wg) := by
        rw [pi1_pairComplex, Q1.Tools.Complexification.finrank_complexifySubmodule]
      rw [h2, h1] at hdim2C
      exact hdim2C
    have hpi2eq : pi1 Wg = pi2 Wg := pi1_eq_pi2_of_le_of_finrank_eq hfW.2.2.1 hdim2R
    have hpi2 : pi2 Wg = U := by
      rw [← hpi2eq]
      exact hpi1
    let ψ : (U × ℝ) →ₗ[ℝ] E × E := φ.comp (graphMap G b)
    have hψinj : Function.Injective ψ := hφinj.comp (graphMap_injective G hb)
    have hWgrange : Wg = LinearMap.range ψ := by
      change (graphMap G b).range.map φ = (φ.comp (graphMap G b)).range
      rw [LinearMap.range_comp]
    have hWgdim : Module.finrank ℝ ↥Wg = Module.finrank ℝ ↥U + 1 := by
      rw [hWgrange]
      have he := LinearEquiv.ofInjective ψ hψinj
      calc
        Module.finrank ℝ ↥(LinearMap.range ψ) = Module.finrank ℝ (U × ℝ) := he.symm.finrank_eq
        _ = Module.finrank ℝ ↥U + 1 := by simp
    have hspecE : ∀ z : ℂ, Module.finrank ℂ ↥(piLam z (pairComplex Wg)) =
        Module.finrank ℝ ↥U := by
      intro z
      have hz := hfW.2.2.2 z
      rw [pi1_pairComplex, finrank_complexifySubmodule] at hz
      rw [hz, hpi1]
    exact hiff.mpr ⟨Wg, hfW, by simpa [U] using hpi1, by simpa [U] using hpi2,
      by simpa [U] using hWgdim, by simpa [U] using hspecE⟩

example : tight_graph_iff_statement := @tight_graph_iff

theorem graph_spectral_iff_rank (G : E →ₗ[ℝ] E) (b : E) :
    (∀ z : ℂ, Module.finrank ℂ ↥(piLam z (pairComplex (graphMap G b).range)) =
        Module.finrank ℂ ↥(pi1 (pairComplex (graphMap G b).range))) ↔
      ∀ z : ℂ, graphRank G b z = Module.finrank ℝ E := by
  constructor
  · intro h z
    have hz := h z
    rw [piLam_pairComplex_graph] at hz
    rw [graphRank]
    exact hz.trans (finrank_pi1_pairComplex_graph G b)
  · intro h z
    rw [piLam_pairComplex_graph, finrank_pi1_pairComplex_graph]
    exact h z

example : graph_spectral_iff_rank_statement := @graph_spectral_iff_rank

theorem tight_iff_exists_graph_rank {W0 T : Submodule ℝ (E × E)}
    (hU : pi1 W0 ⊔ pi2 W0 = ⊤) (hW0 : W0 ≠ ⊥)
    (hpos : 0 < Module.finrank ℝ E + 1 - Module.finrank ℝ ↥W0) :
    IsLeast {t : ℕ | ∃ W, FeasiblePairSpace W0 T W ∧
        t = Module.finrank ℝ ↥W - Module.finrank ℝ ↥W0}
      (Module.finrank ℝ E + 1 - Module.finrank ℝ ↥W0) ↔
    ∃ (G : E →ₗ[ℝ] E) (b : E), b ≠ 0 ∧
      W0 ≤ (graphMap G b).range ∧ (graphMap G b).range ≤ T ∧
      ∀ z : ℂ, graphRank G b z = Module.finrank ℝ E := by
  rw [tight_graph_iff_core (F := E) (W0 := W0) (T := T) hU hW0 hpos]
  constructor
  · rintro ⟨G, b, hb, hf⟩
    refine ⟨G, b, hb, hf.1, hf.2.1, ?_⟩
    intro z
    exact (graph_spectral_iff_rank G b).mp hf.2.2.2 z
  · rintro ⟨G, b, hb, hsub, hT, hrank⟩
    refine ⟨G, b, hb, hsub, hT, ?_, ?_⟩
    · exact pi2_graphMap_range_le_pi1 G b
    · exact (graph_spectral_iff_rank G b).mpr hrank

example : tight_iff_exists_graph_rank_statement := @tight_iff_exists_graph_rank

end RealProjectionTightness

theorem qMin_spectral_lower_bound {n p r0 k : ℕ} (D : SystemData n p r0)
    (N : Matrix (Fin n) (Fin k) ℝ)
    (hN : N.mulVecLin.range = (Matrix.fromRows (D.C * D.A) D.C).mulVecLin.ker)
    (hW0 : fixedRowPairSpace (K := ℝ) D.L0 N D.A ≠ ⊥) :
    (((r0 + (targetDimension (K := ℝ) (fixedRowPairSpace (K := ℝ) D.L0 N D.A) + 1 -
      fixedDimension (K := ℝ) (fixedRowPairSpace (K := ℝ) D.L0 N D.A))) : ℕ) : WithTop ℕ) ≤
      qMin D := by
  classical
  let W0 : Submodule ℝ ((Fin k → ℝ) × (Fin k → ℝ)) :=
    fixedRowPairSpace (K := ℝ) D.L0 N D.A
  have hW0' : W0 ≠ ⊥ := by simpa [W0] using hW0
  have hrow : ∀ (r : ℕ) (R : Matrix (Fin r) (Fin n) ℝ), ValidRows D r R →
      targetDimension (K := ℝ) W0 + 1 - fixedDimension (K := ℝ) W0 ≤ r := by
    intro r R hVR
    let L0R := Matrix.fromRows D.L0 R
    let H := L0R * N
    let HA := L0R * D.A * N
    let W := pairRowSpace H HA
    let Wc := pairRowSpace (H.map (algebraMap ℝ ℂ)) (HA.map (algebraMap ℝ ℂ))
    have hWbridge : (complexifySubmodule W).map (rowPairLinear (ι := Fin k)) = Wc := by
      simpa [W, Wc] using map_complexifySubmodule_pairRowSpace' H HA
    have hVR' := (validRows_iff_projection_conditions D N hN R).mp hVR
    have hVR'' : pi2 (K := ℂ) ((complexifySubmodule W).map (rowPairLinear (ι := Fin k))) ≤
        pi1 (K := ℂ) ((complexifySubmodule W).map (rowPairLinear (ι := Fin k))) ∧
        ∀ z : ℂ,
          Module.finrank ℂ ↥(piLam (K := ℂ) z
              ((complexifySubmodule W).map (rowPairLinear (ι := Fin k)))) =
            Module.finrank ℂ ↥(pi1 (K := ℂ)
              ((complexifySubmodule W).map (rowPairLinear (ι := Fin k)))) := by
      simpa [L0R, H, HA, W] using hVR'
    rw [hWbridge] at hVR''
    have hleWc : pi2 (K := ℂ) Wc ≤ pi1 (K := ℂ) Wc := hVR''.1
    have hspecWc : ∀ z : ℂ,
        Module.finrank ℂ ↥(piLam (K := ℂ) z Wc) =
          Module.finrank ℂ ↥(pi1 (K := ℂ) Wc) := hVR''.2
    have hle_pair : pi2 (K := ℂ) (pairComplex W) ≤ pi1 (K := ℂ) (pairComplex W) := by
      apply (submodule_map_le_map_iff_of_injective
        (complexifyPi (ι := Fin k)).toLinearMap
        (complexifyPi (ι := Fin k)).injective).mp
      rw [← pi2_pairComplex_bridge H HA, ← pi1_pairComplex_bridge H HA]
      exact hleWc
    have hspec_pair : ∀ z : ℂ,
        Module.finrank ℂ ↥(piLam (K := ℂ) z (pairComplex W)) =
          Module.finrank ℂ ↥(pi1 (K := ℂ) (pairComplex W)) := by
      intro z
      have hz := hspecWc z
      rw [piLam_pairComplex_bridge H HA z, pi1_pairComplex_bridge H HA] at hz
      simpa [LinearEquiv.finrank_map_eq] using hz
    have hle_real : pi2 (K := ℝ) W ≤ pi1 (K := ℝ) W := by
      have hC : complexifySubmodule (pi2 (K := ℝ) W) ≤
          complexifySubmodule (pi1 (K := ℝ) W) := by
        simpa [pi1_pairComplex, pi2_pairComplex] using hle_pair
      intro x hx
      have hmem : ((x, (0 : Fin k → ℝ)) : (Fin k → ℝ) × (Fin k → ℝ)) ∈
          complexifySubmodule (pi2 (K := ℝ) W) := ⟨hx, (pi2 (K := ℝ) W).zero_mem⟩
      exact (hC hmem).1
    have hsub : W0 ≤ W := by
      have hs := sandwich (K := ℝ) D.L0 R N D.A
      exact hs.1
    have hlow :=
      Q1.Section02_EquivalentReformulation.Tools.SpectralLowerBound.spectral_extension_lower_bound
        (F := Fin k → ℝ) hW0' hsub hle_real hspec_pair
    have hlow' : targetDimension (K := ℝ) W0 + 1 - fixedDimension (K := ℝ) W0 ≤
        Module.finrank ℝ ↥W - Module.finrank ℝ ↥W0 := by
      simpa [targetDimension, fixedDimension] using hlow
    have hfin : Module.finrank ℝ ↥W ≤ Module.finrank ℝ ↥W0 + r := by
      have hs := sandwich (K := ℝ) D.L0 R N D.A
      exact hs.2.2
    have hs0 : Module.finrank ℝ ↥W0 ≤ Module.finrank ℝ ↥W :=
      Submodule.finrank_mono hsub
    omega
  by_cases hT : ∃ q, Feasible D q
  · let q0 := firstFeasible D hT
    have hqmin : qMin D = (q0 : WithTop ℕ) := qMin_eq_find D hT
    have hfeas : Feasible D q0 := feasible_firstFeasible D hT
    have hr0 : r0 ≤ q0 := hfeas.1
    obtain ⟨R, hVR⟩ := hfeas.2
    have hbound := hrow (q0 - r0) R hVR
    have hnat : r0 + (targetDimension (K := ℝ) W0 + 1 -
        fixedDimension (K := ℝ) W0) ≤ q0 := by
      omega
    rw [hqmin]
    exact WithTop.coe_le_coe.mpr hnat
  · rw [(qMin_eq_top_iff D).mpr hT]
    simp

example : qMin_spectral_lower_bound_statement := @qMin_spectral_lower_bound

end Q1.Section02_EquivalentReformulation.Subsection04_MinimalOrder.SpectralTightness
