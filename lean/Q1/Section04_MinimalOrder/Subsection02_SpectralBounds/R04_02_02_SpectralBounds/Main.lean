import Q1.Section00_EquivalentReformulation.Subsection03_Projections.R00_03_01_RowSpaceForm.Auxiliary
import Mathlib

/-! 04.02.02 紧性判据：图扩张 `W(G,b)` 的构造、维数与从子空间抽取图。 -/

namespace Q1.Section04_MinimalOrder.Subsection02_SpectralBounds.SpectralBounds040202

open Module LinearMap
open Q1.Section00_EquivalentReformulation.Subsection03_Projections.RowSpaceForm

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

def graphWithInput (G : E →ₗ[ℝ] E) (b : E) : Set (E × E) :=
  {p | ∃ α : ℝ, p.2 = G p.1 + α • b}

/-- 图扩张的线性参数化：`(h, α) ↦ (h, Gh + α b)`。 -/
def graphMap (G : E →ₗ[ℝ] E) (b : E) : (E × ℝ) →ₗ[ℝ] E × E where
  toFun p := (p.1, G p.1 + p.2 • b)
  map_add' p q := by
    ext
    · simp
    · simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul]
      abel
  map_smul' c p := by
    ext
    · simp
    · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, smul_smul, RingHom.id_apply]
      ring

/-- `graphMap` 的像就是文档中的 `W(G,b)`。 -/
theorem graphMap_range_coe (G : E →ₗ[ℝ] E) (b : E) :
    ((graphMap G b).range : Set (E × E)) = graphWithInput G b := by
  ext p
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨q.2, by rw [← hq]; rfl⟩
  · rintro ⟨α, hα⟩
    exact ⟨(p.1, α), Prod.ext rfl hα.symm⟩

/-- `b ≠ 0` 时 `graphMap` 是单射。 -/
theorem graphMap_injective (G : E →ₗ[ℝ] E) {b : E} (hb : b ≠ 0) :
    Function.Injective (graphMap G b) := by
  intro p q h
  have h1 : p.1 = q.1 := by
    simpa [graphMap] using congrArg Prod.fst h
  have h2 : G p.1 + p.2 • b = G q.1 + q.2 • b := by
    simpa [graphMap] using congrArg Prod.snd h
  rw [h1] at h2
  have h2' : p.2 • b = q.2 • b := add_left_cancel h2
  have hsub : (p.2 - q.2) • b = 0 := by
    rw [sub_smul, h2', sub_self]
  have hzero : p.2 - q.2 = 0 := by
    rcases smul_eq_zero.mp hsub with h | h
    · exact h
    · exact absurd h hb
  exact Prod.ext h1 (sub_eq_zero.mp hzero)

/-- `b ≠ 0` 时图扩张的维数是 `dim E + 1`。 -/
theorem graphMap_finrank (G : E →ₗ[ℝ] E) {b : E} (hb : b ≠ 0) :
    finrank ℝ ↥(graphMap G b).range = finrank ℝ E + 1 := by
  have hker : LinearMap.ker (graphMap G b) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (graphMap_injective G hb)
  have h := LinearMap.finrank_range_add_finrank_ker (graphMap G b)
  rw [hker, finrank_bot, add_zero, Module.finrank_prod] at h
  simpa using h

/-- 从满第一投影、维数 `dim E + 1` 的子空间 `W` 抽取图参数 `(G,b)`。 -/
theorem exists_graphMap_of_shape {W : Submodule ℝ (E × E)}
    (hpi : pi1 W = ⊤) (hdim : finrank ℝ ↥W = finrank ℝ E + 1) :
    ∃ (G : E →ₗ[ℝ] E) (b : E), b ≠ 0 ∧ (graphMap G b).range = W := by
  classical
  let f : W →ₗ[ℝ] E := (LinearMap.fst ℝ E E).comp W.subtype
  have hfr : f.range = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro x
    have hx : x ∈ pi1 W := by rw [hpi]; exact Submodule.mem_top
    rw [pi1, Submodule.mem_map] at hx
    obtain ⟨w, hw, hwx⟩ := hx
    exact ⟨⟨w, hw⟩, hwx⟩
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective f hfr
  have hkerdim : finrank ℝ ↥(LinearMap.ker f) = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker f
    rw [hfr, finrank_top, hdim] at h
    omega
  have hne : LinearMap.ker f ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hkerdim
    omega
  obtain ⟨v, hvmem, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hv1 : (v : E × E).1 = 0 := LinearMap.mem_ker.mp hvmem
  let b : E := (v : E × E).2
  have hb : b ≠ 0 := by
    intro hb0
    exact hvne (Subtype.ext (Prod.ext hv1 hb0))
  let G : E →ₗ[ℝ] E := (LinearMap.snd ℝ E E).comp (W.subtype.comp s)
  let vk : LinearMap.ker f := ⟨v, hvmem⟩
  have hvk : vk ≠ 0 := fun h => hvne (congrArg Subtype.val h)
  have hspan : ∀ z : LinearMap.ker f, ∃ c : ℝ, c • vk = z :=
    (finrank_eq_one_iff_of_nonzero' (V := LinearMap.ker f) vk hvk).mp hkerdim
  refine ⟨G, b, hb, ?_⟩
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    have hmem : (s q.1 : E × E) + q.2 • (v : E × E) ∈ W :=
      W.add_mem (s q.1).2 (Submodule.smul_mem _ q.2 v.2)
    have hcoord : (s q.1 : E × E) + q.2 • (v : E × E) = graphMap G b q := by
      ext
      · have hs' : ((s q.1 : W) : E × E).1 = q.1 := LinearMap.congr_fun hs q.1
        simp [graphMap, hv1, hs']
      · simp [graphMap, G, b]
    rw [← hcoord]
    exact hmem
  · intro hp
    let z : W := ⟨p - (s p.1 : E × E), W.sub_mem hp (s p.1).2⟩
    have hz : z ∈ LinearMap.ker f := by
      apply LinearMap.mem_ker.mpr
      have hs' : ((s p.1 : W) : E × E).1 = p.1 := LinearMap.congr_fun hs p.1
      change (p - (s p.1 : E × E)).1 = 0
      simp [hs']
    obtain ⟨c, hc⟩ := hspan ⟨z, hz⟩
    have hc' : c • (v : E × E) = p - (s p.1 : E × E) := by
      have h := congrArg (fun w : LinearMap.ker f => ((w : W) : E × E)) hc
      simpa [vk, z] using h
    refine ⟨(p.1, c), ?_⟩
    ext
    · simp [graphMap]
    · have hsec := congrArg Prod.snd hc'
      have hsec' : c • (v : E × E).2 = p.2 - ((s p.1 : W) : E × E).2 := by
        simpa using hsec
      have h2 : p.2 = ((s p.1 : W) : E × E).2 + c • (v : E × E).2 := by
        calc p.2 = (p.2 - ((s p.1 : W) : E × E).2) + ((s p.1 : W) : E × E).2 := by abel
          _ = c • (v : E × E).2 + ((s p.1 : W) : E × E).2 := by rw [← hsec']
          _ = ((s p.1 : W) : E × E).2 + c • (v : E × E).2 := by abel
      change ((s p.1 : W) : E × E).2 + c • b = p.2
      rw [show b = (v : E × E).2 from rfl]
      exact h2.symm

end Q1.Section04_MinimalOrder.Subsection02_SpectralBounds.SpectralBounds040202
