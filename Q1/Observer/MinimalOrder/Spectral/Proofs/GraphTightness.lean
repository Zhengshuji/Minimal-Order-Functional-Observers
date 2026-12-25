import Architect
import Q1.Observer.MinimalOrder.Spectral.Statements
import Q1.Observer.MinimalOrder.Spectral.Proofs.GraphExpansion
import Q1.Observer.MinimalOrder.Spectral.Proofs.LowerBound
import Q1.Observer.MinimalOrder.Spectral.Proofs.Tightness
import Q1.LinearAlgebra.RealPairComplex

set_option maxHeartbeats 1600000

/-!
# 02.04.02 图扩张的复化、谱投影与紧性

`pairComplex (graphMap G b).range` 的成员刻画、方向投影、第一投影维数，
以及从满第一、第二投影的子空间抽取图参数的工具。
-/

namespace Q1.Observer.MinimalOrder.Spectral

open Module Matrix
open Q1.LinearAlgebra.RowPair
open Q1.LinearAlgebra.Complexification
open Q1.LinearAlgebra.RealPairComplex

section RealProjectionTightness
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- 目标直积使用标准直积模结构。 -/
local instance graphPairProdModule :
    Module ℂ
      (Q1.LinearAlgebra.Complexification E × Q1.LinearAlgebra.Complexification E) :=
  Prod.instModule

theorem mem_pairComplex_graph (G : E →ₗ[ℝ] E) (b : E)
    (p : Q1.LinearAlgebra.Complexification E × Q1.LinearAlgebra.Complexification E) :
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
    · simp [complexifyLinear, Q1.LinearAlgebra.Complexification.smul_fst, hq1snd]
    · simp [complexifyLinear, Q1.LinearAlgebra.Complexification.smul_snd, hq2snd]
  · rintro ⟨β, hβ⟩
    constructor
    · refine ⟨(p.1.1, β.re), ?_⟩
      ext
      · rfl
      · have h := congrArg Prod.fst hβ
        simpa [graphMap, complexifyLinear, Q1.LinearAlgebra.Complexification.smul_fst] using h.symm
    · refine ⟨(p.1.2, β.im), ?_⟩
      ext
      · rfl
      · have h := congrArg Prod.snd hβ
        simpa [graphMap, complexifyLinear, Q1.LinearAlgebra.Complexification.smul_snd] using h.symm

/-- 复频率下 `π_z(W(G,b)) = (zI - Gℂ)Eℂ + span{b}`。 -/
theorem piLam_pairComplex_graph (G : E →ₗ[ℝ] E) (b : E) (z : ℂ) :
    piLam z (pairComplex (graphMap G b).range) =
      (z • LinearMap.id - complexifyLinear G).range ⊔
        Submodule.span ℂ ({(b, 0)} : Set (Q1.LinearAlgebra.Complexification E)) := by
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
        Submodule.span ℂ ({(b, 0)} : Set (Q1.LinearAlgebra.Complexification E))
    rw [hβ]
    refine Submodule.mem_sup.mpr
      ⟨((z • LinearMap.id - complexifyLinear G :
          Q1.LinearAlgebra.Complexification E →ₗ[ℂ] Q1.LinearAlgebra.Complexification E) p.1),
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
    Q1.LinearAlgebra.Complexification.finrank_complexifySubmodule]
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

end Q1.Observer.MinimalOrder.Spectral
