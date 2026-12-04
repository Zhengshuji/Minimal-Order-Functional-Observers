import Q1.Section00_EquivalentReformulation.Subsection03_Projections.R00_03_02_StructureBound.RealComplex
import Q1.Section00_EquivalentReformulation.Subsection03_Projections.R00_03_01_RowSpaceForm.ProjectionComplex
import Q1.Section04_MinimalOrder.Subsection02_SpectralBounds.R04_02_02_SpectralBounds.Main

/-! 04.02.02：图扩张在复频率下的投影。 -/

set_option maxHeartbeats 1600000

namespace Q1.Section04_MinimalOrder.Subsection02_SpectralBounds.SpectralBounds040202

open Module LinearMap
open Q1.Section00_EquivalentReformulation.Subsection03_Projections.RowSpaceForm
open Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound
open Q1.Tools

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- 统一使用普通乘积模结构，避免复化实例与乘积实例的钻石。 -/
local instance (priority := 10000) instProdModule :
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

end Q1.Section04_MinimalOrder.Subsection02_SpectralBounds.SpectralBounds040202
