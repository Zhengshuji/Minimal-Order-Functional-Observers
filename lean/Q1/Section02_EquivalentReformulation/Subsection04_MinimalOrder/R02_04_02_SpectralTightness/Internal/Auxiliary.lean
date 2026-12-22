import Q1.Section02_EquivalentReformulation.Subsection04_MinimalOrder.R02_04_02_SpectralTightness.Statements

set_option maxHeartbeats 1600000

/-! R02_04_02_SpectralTightness 的辅助引理。 -/

namespace Q1.Section02_EquivalentReformulation.Subsection04_MinimalOrder.SpectralTightness

open Module Matrix
open Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm
open Q1.Tools.LinearAlgebra.Subsection03_Projections.StructureBound
open Q1.Tools
open Q1.Tools.Complexification
open Q1.Section02_EquivalentReformulation.Tools.GraphExpansion
open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel
open Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.QuotientFreeRows
section RealProjectionTightness
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

local instance (priority := 10000) :
    Module ℂ (Complexification E × Complexification E) := Prod.instModule

/-- `pairComplex` 中图扩张的成员刻画。 -/
theorem mem_pairComplex_graph (G : E →ₗ[ℝ] E) (b : E)
    (p : Complexification E × Complexification E) :
    p ∈ pairComplex (graphMap G b).range ↔
      ∃ β : ℂ, p.2 = complexifyLinear G p.1 + β • (b, 0) := by
  rw [mem_pairComplex]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨q1, hq1⟩ := h1
    obtain ⟨q2, hq2⟩ := h2
    have hq1fst : q1.1 = p.1.1 := by
      simpa [graphMap] using congrArg Prod.fst hq1
    have hq2fst : q2.1 = p.1.2 := by
      simpa [graphMap] using congrArg Prod.fst hq2
    have hq1snd : p.2.1 = G p.1.1 + q1.2 • b := by
      have h := congrArg Prod.snd hq1
      simpa [graphMap, hq1fst] using h.symm
    have hq2snd : p.2.2 = G p.1.2 + q2.2 • b := by
      have h := congrArg Prod.snd hq2
      simpa [graphMap, hq2fst] using h.symm
    refine ⟨⟨q1.2, q2.2⟩, ?_⟩
    ext
    · simp [complexifyLinear, Complexification.smul_fst, hq1snd]
    · simp [complexifyLinear, Complexification.smul_snd, hq2snd]
  · rintro ⟨β, hβ⟩
    constructor
    · refine ⟨(p.1.1, β.re), ?_⟩
      ext
      · rfl
      · have h := congrArg Prod.fst hβ
        simpa [graphMap, complexifyLinear, Complexification.smul_fst] using h.symm
    · refine ⟨(p.1.2, β.im), ?_⟩
      ext
      · rfl
      · have h := congrArg Prod.snd hβ
        simpa [graphMap, complexifyLinear, Complexification.smul_snd] using h.symm

/-- 复频率下 `π_z(W(G,b)) = (zI - Gℂ)Eℂ + span{b}`。 -/
theorem piLam_pairComplex_graph (G : E →ₗ[ℝ] E) (b : E) (z : ℂ) :
    piLam z (pairComplex (graphMap G b).range) =
      (z • LinearMap.id - complexifyLinear G).range ⊔
        Submodule.span ℂ ({(b, 0)} : Set (Complexification E)) := by
  ext x
  constructor
  · intro hx
    rw [piLam, Submodule.mem_map] at hx
    obtain ⟨p, hp, hpx⟩ := hx
    rw [← hpx]
    rw [mem_pairComplex_graph] at hp
    obtain ⟨β, hβ⟩ := hp
    change z • p.1 - p.2 ∈
      (z • LinearMap.id - complexifyLinear G).range ⊔
        Submodule.span ℂ ({(b, 0)} : Set (Complexification E))
    rw [hβ]
    refine Submodule.mem_sup.mpr
      ⟨((z • LinearMap.id - complexifyLinear G :
          Complexification E →ₗ[ℂ] Complexification E) p.1),
        ⟨p.1, rfl⟩, (-β) • (b, 0), ?_, ?_⟩
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton (b, 0)))
    · change (z • p.1 - complexifyLinear G p.1) + (-β) • (b, 0) =
        z • p.1 - (complexifyLinear G p.1 + β • (b, 0))
      module
  · intro hx
    rw [Submodule.mem_sup] at hx
    obtain ⟨y, hy, w, hw, hyw⟩ := hx
    obtain ⟨h, rfl⟩ := hy
    rw [Submodule.mem_span_singleton] at hw
    obtain ⟨c, hc⟩ := hw
    rw [← hc] at hyw
    refine Submodule.mem_map.mpr
      ⟨(h, complexifyLinear G h + (-c) • (b, 0)), ?_, ?_⟩
    · rw [mem_pairComplex_graph]
      exact ⟨-c, rfl⟩
    · rw [← hyw]
      change z • h - (complexifyLinear G h + (-c) • (b, 0)) =
        (z • h - complexifyLinear G h) + c • (b, 0)
      module

/-- 图扩张的第一投影复化维数等于 `dim E`。 -/
theorem finrank_pi1_pairComplex_graph (G : E →ₗ[ℝ] E) (b : E) :
    Module.finrank ℂ ↥(pi1 (K := ℂ) (pairComplex (graphMap G b).range)) =
      Module.finrank ℝ E := by
  rw [pi1_pairComplex, pi1_graphMap_range,
    Q1.Tools.Complexification.finrank_complexifySubmodule]
  simp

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
end RealProjectionTightness

section ComplexPairBridge

variable {ι : Type*}

local instance (priority := 10000) :
    Module ℂ (Complexification (ι → ℝ) × Complexification (ι → ℝ)) := Prod.instModule

/-- 复化行对空间到复行对空间的坐标重排。 -/
noncomputable def complexPairPi :
    (Complexification (ι → ℝ) × Complexification (ι → ℝ)) ≃ₗ[ℂ]
      ((ι → ℂ) × (ι → ℂ)) where
  toFun p := (complexifyPi p.1, complexifyPi p.2)
  invFun z := ((complexifyPi (ι := ι)).symm z.1, (complexifyPi (ι := ι)).symm z.2)
  left_inv p := by
    apply Prod.ext
    · exact (complexifyPi (ι := ι)).left_inv p.1
    · exact (complexifyPi (ι := ι)).left_inv p.2
  right_inv z := by
    apply Prod.ext
    · exact (complexifyPi (ι := ι)).right_inv z.1
    · exact (complexifyPi (ι := ι)).right_inv z.2
  map_add' p q := by
    apply Prod.ext
    · exact map_add (complexifyPi (ι := ι)) p.1 q.1
    · exact map_add (complexifyPi (ι := ι)) p.2 q.2
  map_smul' c p := by
    apply Prod.ext
    · exact map_smul (complexifyPi (ι := ι)) c p.1
    · exact map_smul (complexifyPi (ι := ι)) c p.2

@[simp] theorem complexPairPi_apply
    (p : Complexification (ι → ℝ) × Complexification (ι → ℝ)) :
    complexPairPi p = (complexifyPi p.1, complexifyPi p.2) := rfl

/-- `complexPairPi` 与第一投影相容（逐点）。 -/
theorem pi1_complexPairPi (u : Complexification (ι → ℝ) × Complexification (ι → ℝ)) :
    LinearMap.fst ℂ (ι → ℂ) (ι → ℂ) (complexPairPi (ι := ι) u) =
      complexifyPi (ι := ι)
        (LinearMap.fst ℂ (Complexification (ι → ℝ)) (Complexification (ι → ℝ)) u) := rfl

/-- `complexPairPi` 与第二投影相容（逐点）。 -/
theorem pi2_complexPairPi (u : Complexification (ι → ℝ) × Complexification (ι → ℝ)) :
    LinearMap.snd ℂ (ι → ℂ) (ι → ℂ) (complexPairPi (ι := ι) u) =
      complexifyPi (ι := ι)
        (LinearMap.snd ℂ (Complexification (ι → ℝ)) (Complexification (ι → ℝ)) u) := rfl

/-- `complexPairPi` 与方向投影相容（逐点）。 -/
theorem piLam_complexPairPi (z : ℂ)
    (u : Complexification (ι → ℝ) × Complexification (ι → ℝ)) :
    (z • LinearMap.fst ℂ (ι → ℂ) (ι → ℂ) - LinearMap.snd ℂ (ι → ℂ) (ι → ℂ))
        (complexPairPi (ι := ι) u) =
      complexifyPi (ι := ι)
        ((z • LinearMap.fst ℂ (Complexification (ι → ℝ)) (Complexification (ι → ℝ))
          - LinearMap.snd ℂ (Complexification (ι → ℝ)) (Complexification (ι → ℝ))) u) := by
  simp [complexPairPi_apply]

/-- `pairComplex` 的 `complexPairPi` 重排与矩阵行对空间的复化一致。 -/
theorem map_pairComplex_eq_pairRowSpace {q : Type*} [Fintype q] {ι : Type*} [Fintype ι]
    (H HA : Matrix q ι ℝ) :
    (pairComplex (pairRowSpace H HA)).map
        (complexPairPi (ι := ι)).toLinearMap =
      pairRowSpace (H.map (algebraMap ℝ ℂ)) (HA.map (algebraMap ℝ ℂ)) := by
  rw [← map_complexifySubmodule_pairRowSpace H HA]
  unfold pairComplex
  apply Submodule.ext
  intro p
  simp only [Submodule.mem_map]
  constructor
  · rintro ⟨u, ⟨s, hs, hsu⟩, hup⟩
    subst hsu
    exact ⟨s, hs, by rw [← hup]; rfl⟩
  · rintro ⟨s, hs, hsp⟩
    exact ⟨complexifyProdLinear s, ⟨s, hs, rfl⟩, by rw [← hsp]; rfl⟩

/-- 第一投影在坐标重排下不变。 -/
theorem pi1_pairComplex_bridge {q : Type*} [Fintype q] {ι : Type*} [Fintype ι]
    (H HA : Matrix q ι ℝ) :
    pi1 (K := ℂ) (pairRowSpace (H.map (algebraMap ℝ ℂ)) (HA.map (algebraMap ℝ ℂ))) =
      (pi1 (K := ℂ) (pairComplex (pairRowSpace H HA))).map
        (complexifyPi (ι := ι)).toLinearMap := by
  rw [← map_pairComplex_eq_pairRowSpace H HA]
  apply Submodule.ext
  intro x
  simp only [pi1, Submodule.mem_map]
  constructor
  · rintro ⟨u, ⟨s, hs, hsu⟩, hxu⟩
    refine ⟨LinearMap.fst ℂ (Complexification (ι → ℝ)) (Complexification (ι → ℝ)) s,
      ⟨s, hs, rfl⟩, ?_⟩
    rw [← hxu, ← hsu]
    exact (pi1_complexPairPi (ι := ι) s).symm
  · rintro ⟨u, ⟨s, hs, hsu⟩, hxu⟩
    subst hsu
    exact ⟨complexPairPi s, ⟨s, hs, rfl⟩, by
      rw [← hxu]
      exact pi1_complexPairPi (ι := ι) s⟩

/-- 第二投影在坐标重排下不变。 -/
theorem pi2_pairComplex_bridge {q : Type*} [Fintype q] {ι : Type*} [Fintype ι]
    (H HA : Matrix q ι ℝ) :
    pi2 (K := ℂ) (pairRowSpace (H.map (algebraMap ℝ ℂ)) (HA.map (algebraMap ℝ ℂ))) =
      (pi2 (K := ℂ) (pairComplex (pairRowSpace H HA))).map
        (complexifyPi (ι := ι)).toLinearMap := by
  rw [← map_pairComplex_eq_pairRowSpace H HA]
  apply Submodule.ext
  intro x
  simp only [pi2, Submodule.mem_map]
  constructor
  · rintro ⟨u, ⟨s, hs, hsu⟩, hxu⟩
    refine ⟨LinearMap.snd ℂ (Complexification (ι → ℝ)) (Complexification (ι → ℝ)) s,
      ⟨s, hs, rfl⟩, ?_⟩
    rw [← hxu, ← hsu]
    exact (pi2_complexPairPi (ι := ι) s).symm
  · rintro ⟨u, ⟨s, hs, hsu⟩, hxu⟩
    subst hsu
    exact ⟨complexPairPi s, ⟨s, hs, rfl⟩, by
      rw [← hxu]
      exact pi2_complexPairPi (ι := ι) s⟩

/-- 方向投影在坐标重排下不变。 -/
theorem piLam_pairComplex_bridge {q : Type*} [Fintype q] {ι : Type*} [Fintype ι]
    (H HA : Matrix q ι ℝ) (z : ℂ) :
    piLam (K := ℂ) z (pairRowSpace (H.map (algebraMap ℝ ℂ)) (HA.map (algebraMap ℝ ℂ))) =
      (piLam (K := ℂ) z (pairComplex (pairRowSpace H HA))).map
        (complexifyPi (ι := ι)).toLinearMap := by
  rw [← map_pairComplex_eq_pairRowSpace H HA]
  apply Submodule.ext
  intro x
  simp only [piLam, Submodule.mem_map]
  constructor
  · rintro ⟨u, ⟨s, hs, hsu⟩, hxu⟩
    refine ⟨(z • LinearMap.fst ℂ (Complexification (ι → ℝ)) (Complexification (ι → ℝ))
        - LinearMap.snd ℂ (Complexification (ι → ℝ)) (Complexification (ι → ℝ))) s,
      ⟨s, hs, rfl⟩, ?_⟩
    rw [← hxu, ← hsu]
    exact (piLam_complexPairPi (ι := ι) z s).symm
  · rintro ⟨u, ⟨s, hs, hsu⟩, hxu⟩
    subst hsu
    exact ⟨complexPairPi s, ⟨s, hs, rfl⟩, by
      rw [← hxu]
      exact piLam_complexPairPi (ι := ι) z s⟩

/-- 注入线性映射下的子空间包含关系可以回推。 -/
theorem submodule_map_le_map_iff_of_injective {R M N : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (hf : Function.Injective f)
    {U V : Submodule R M} :
    U.map f ≤ V.map f ↔ U ≤ V := by
  constructor
  · intro h x hx
    have hfx : f x ∈ V.map f := h ⟨x, hx, rfl⟩
    rcases hfx with ⟨y, hy, hyx⟩
    have : y = x := hf hyx
    simpa [this] using hy
  · intro h
    exact Submodule.map_mono h

/-- 复化子空间的包含关系可以回推到实子空间。 -/
theorem complexifySubmodule_le_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {U V : Submodule ℝ E} :
    complexifySubmodule U ≤ complexifySubmodule V ↔ U ≤ V := by
  constructor
  · intro h x hx
    have hmem : ((x, (0 : E)) : E × E) ∈ complexifySubmodule U := ⟨hx, U.zero_mem⟩
    exact (h hmem).1
  · intro h
    exact complexifySubmodule_mono h

end ComplexPairBridge

/-- 02.04.02.7 的核心情形：当 `π₁W₀ ⊔ π₂W₀` 已经等于环境空间时，
图扩张紧性判据成立。一般环境空间情形由正文目标 `tight_graph_iff` 处理。 -/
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
