import Q1.Section02_EquivalentReformulation.Tools.SpectralLowerBound
import Q1.Section02_EquivalentReformulation.Tools.GraphExpansion
import Q1.Section02_EquivalentReformulation.Tools.GraphTightness
import Q1.Section00_EquivalentReformulation.Subsection03_Projections.R00_03_01_RowSpaceForm.Main

/-! 02.04.02：谱下界与紧性的 Section 02 接口（当前只迁移谱下界与图扩张定义）。 -/

namespace Q1.Section02_EquivalentReformulation.Subsection04_MinimalOrder.SpectralTightness

open Module Matrix
open Q1.Section00_EquivalentReformulation.Subsection03_Projections.RowSpaceForm
open Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound
open Q1.Tools
open Q1.Tools.Complexification
open Q1.Section02_EquivalentReformulation.Tools.GraphExpansion

variable {K : Type*} [Field K]

/-- 02.04.02.1：规定行投影与目标空间 `W₀`。 -/
abbrev fixedPairSpace {q n k : ℕ} (L0 : Matrix (Fin q) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K) :
    Submodule K ((Fin k → K) × (Fin k → K)) :=
  pairRowSpace (L0 * N) (L0 * (A * N))

/-- 02.04.02.1：目标空间 `E = U₀ + V₀` 的维数 `a`。 -/
noncomputable def targetDimension {F : Type*} [AddCommGroup F] [Module K F]
    (W0 : Submodule K (F × F)) : ℕ :=
  Module.finrank K ↥(pi1 W0 ⊔ pi2 W0)

/-- 02.04.02.1：固定行空间的维数 `s₀`。 -/
noncomputable def fixedDimension {F : Type*} [AddCommGroup F] [Module K F]
    (W0 : Submodule K (F × F)) : ℕ :=
  Module.finrank K ↥W0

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

end ComplexSpectral

/-- 02.04.02.6：图扩张 `W(G,b) = {(h, Gh + αb) : h ∈ E, α ∈ ℂ}`。 -/
def graphSubspace {E : Type*} [AddCommGroup E] [Module ℂ E]
    (G : E →ₗ[ℂ] E) (b : E) : Submodule ℂ (E × E) :=
  Submodule.span ℂ (Set.range (fun p : E × ℂ => (p.1, G p.1 + p.2 • b)))


section RealProjectionTightness

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

local instance (priority := 10000) instProdModuleTight :
    Module ℂ (Complexification E × Complexification E) := Prod.instModule

def FeasiblePairSpace (W0 T W : Submodule ℝ (E × E)) : Prop :=
  W0 ≤ W ∧ W ≤ T ∧ pi2 W ≤ pi1 W ∧
    ∀ z : ℂ, Module.finrank ℂ ↥(piLam z (pairComplex W)) =
      Module.finrank ℂ ↥(pi1 (pairComplex W))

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
    have hb := Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound.real_structure_bound
      hle hωpos hspec
    have hωeq : Module.finrank ℝ ↥(pi1 W) =
        Module.finrank ℝ ↥(pi1 W0 ⊔ pi2 W0) := by
      have hEledim := Submodule.finrank_mono hEleq
      omega
    have hpi1eq : pi1 W = pi1 W0 ⊔ pi2 W0 :=
      Q1.Section00_EquivalentReformulation.Subsection03_Projections.RowSpaceForm.eq_of_le_of_finrank_eq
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


lemma exists_graphMap_of_projection (U : Submodule ℝ E) (W : Submodule ℝ (E × E))
    (hpi1 : pi1 W = U) (hpi2 : pi2 W = U)
    (hdim : Module.finrank ℝ ↥W = Module.finrank ℝ ↥U + 1) :
    ∃ (G : U →ₗ[ℝ] U) (b : U), b ≠ 0 ∧
      (graphMap G b).range.map (LinearMap.prodMap U.subtype U.subtype) = W := by
  classical
  let φ : U × U →ₗ[ℝ] E × E := LinearMap.prodMap U.subtype U.subtype
  have hφinj : Function.Injective φ := by
    intro a b h
    simp only [φ, LinearMap.prodMap_apply, Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
  have hWsub : W ≤ U.prod U := by
    intro p hp
    rw [Submodule.mem_prod]
    constructor
    · have : p.1 ∈ pi1 W := ⟨p, hp, rfl⟩
      simpa [hpi1] using this
    · have : p.2 ∈ pi2 W := ⟨p, hp, rfl⟩
      simpa [hpi2] using this
  have hφrange : φ.range = U.prod U := by
    ext p
    constructor
    · rintro ⟨x, rfl⟩
      rw [Submodule.mem_prod]
      exact ⟨x.1.2, x.2.2⟩
    · intro hp
      rw [Submodule.mem_prod] at hp
      refine ⟨(⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩), ?_⟩
      rfl
  let W' : Submodule ℝ (U × U) := W.comap φ
  have hmap : W'.map φ = W := by
    rw [Submodule.map_comap_eq, hφrange, inf_eq_right.mpr hWsub]
  have hpi1W' : pi1 W' = ⊤ := by
    apply le_antisymm
    · intro u _; trivial
    · intro u _
      have hu : (u : E) ∈ pi1 W := by simpa [hpi1]
      rcases hu with ⟨p, hp, hpu⟩
      have hpU : p ∈ U.prod U := hWsub hp
      rw [Submodule.mem_prod] at hpU
      let q : U × U := (u, ⟨p.2, hpU.2⟩)
      have hq : q ∈ W' := by
        change φ q ∈ W
        have hφq : φ q = p := by
          ext
          · simpa [φ, q] using hpu.symm
          · simp [φ, q]
        rw [hφq]
        exact hp
      exact ⟨q, hq, rfl⟩
  let g : W' →ₗ[ℝ] W :=
    (φ.comp W'.subtype).codRestrict W (fun x => x.2)
  have hg_bij : Function.Bijective g := by
    constructor
    · intro x y h
      have h' : φ x.1 = φ y.1 := congrArg Subtype.val h
      exact Subtype.ext (hφinj h')
    · intro y
      have hy : (y : E × E) ∈ W'.map φ := by
        rw [hmap]
        exact y.2
      rcases hy with ⟨x, hx, hxy⟩
      refine ⟨⟨x, hx⟩, ?_⟩
      apply Subtype.ext
      exact hxy
  have hfinrankW' : Module.finrank ℝ ↥W' = Module.finrank ℝ ↥W :=
    (LinearEquiv.ofBijective g hg_bij).finrank_eq
  have hdim' : Module.finrank ℝ ↥W' = Module.finrank ℝ ↥U + 1 := by
    simpa [hfinrankW'] using hdim
  obtain ⟨G, b, hb, hrange⟩ := exists_graphMap_of_shape (E := U) (W := W') hpi1W' hdim'
  refine ⟨G, b, hb, ?_⟩
  rw [hrange]
  exact hmap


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

end RealProjectionTightness


/-- 02.04.02.7 的核心情形：当 `π₁W₀ ⊔ π₂W₀` 已经等于环境空间时，
图扩张紧性判据成立。一般子空间情形仍待补归约。 -/
theorem tight_graph_iff_core {F : Type*} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] {W0 T : Submodule ℝ (F × F)}
    (hU : pi1 W0 ⊔ pi2 W0 = ⊤) (hW0 : W0 ≠ ⊥)
    (hpos : 0 < Module.finrank ℝ F + 1 - Module.finrank ℝ ↥W0) :
    IsLeast {t : ℕ | ∃ W, FeasiblePairSpace W0 T W ∧
        t = Module.finrank ℝ ↥W - Module.finrank ℝ ↥W0}
      (Module.finrank ℝ F + 1 - Module.finrank ℝ ↥W0) ↔
    ∃ (G : F →ₗ[ℝ] F) (b : F), b ≠ 0 ∧
      FeasiblePairSpace W0 T (graphMap G b).range := by
  simpa [FeasiblePairSpace, Q1.Section02_EquivalentReformulation.Tools.GraphTightness.feasible]
    using Q1.Section02_EquivalentReformulation.Tools.GraphTightness.tight_graph_iff
      (E := F) (W0 := W0) (T := T) hU hW0 hpos

end Q1.Section02_EquivalentReformulation.Subsection04_MinimalOrder.SpectralTightness
