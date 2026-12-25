import Mathlib
import Q1.LinearAlgebra.ComplexificationPair
import Q1.LinearAlgebra.RealPairComplex
import Q1.Observer.Subspace.Proofs.ValidRows

/-!
# 02.04.02 复化行对桥接

`pairComplex W` 位于 `Complexification E × Complexification E`；`complexPairPi`
把两个坐标的复化送到 `Eℂ × Eℂ`，并保持第一、第二与方向投影。这样
`ValidRows` 的复压缩条件可以搬回实空间 `pairComplex W` 的谱条件。
-/

namespace Q1.Observer.MinimalOrder.Spectral

open Module Matrix
open Q1.LinearAlgebra.RowPair
open Q1.LinearAlgebra.Complexification
open Q1.LinearAlgebra.RealPairComplex

section ComplexPairBridge

variable {ι : Type*}

local instance (priority := 10000) complexPairPiModule :
    Module ℂ
      (Q1.LinearAlgebra.Complexification (ι → ℝ) ×
        Q1.LinearAlgebra.Complexification (ι → ℝ)) :=
  Prod.instModule

/-- 复化行对空间到复行对空间的坐标重排。 -/
noncomputable def complexPairPi :
    (Q1.LinearAlgebra.Complexification (ι → ℝ) ×
        Q1.LinearAlgebra.Complexification (ι → ℝ)) ≃ₗ[ℂ]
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
    (p : Q1.LinearAlgebra.Complexification (ι → ℝ) ×
      Q1.LinearAlgebra.Complexification (ι → ℝ)) :
    complexPairPi p = (complexifyPi p.1, complexifyPi p.2) := rfl

/-- `complexPairPi` 与第一投影相容（逐点）。 -/
theorem pi1_complexPairPi
    (u : Q1.LinearAlgebra.Complexification (ι → ℝ) ×
      Q1.LinearAlgebra.Complexification (ι → ℝ)) :
    LinearMap.fst ℂ (ι → ℂ) (ι → ℂ) (complexPairPi (ι := ι) u) =
      complexifyPi (ι := ι)
        (LinearMap.fst ℂ (Q1.LinearAlgebra.Complexification (ι → ℝ))
          (Q1.LinearAlgebra.Complexification (ι → ℝ)) u) := rfl

/-- `complexPairPi` 与第二投影相容（逐点）。 -/
theorem pi2_complexPairPi
    (u : Q1.LinearAlgebra.Complexification (ι → ℝ) ×
      Q1.LinearAlgebra.Complexification (ι → ℝ)) :
    LinearMap.snd ℂ (ι → ℂ) (ι → ℂ) (complexPairPi (ι := ι) u) =
      complexifyPi (ι := ι)
        (LinearMap.snd ℂ (Q1.LinearAlgebra.Complexification (ι → ℝ))
          (Q1.LinearAlgebra.Complexification (ι → ℝ)) u) := rfl

/-- `complexPairPi` 与方向投影相容（逐点）。 -/
theorem piLam_complexPairPi (z : ℂ)
    (u : Q1.LinearAlgebra.Complexification (ι → ℝ) ×
      Q1.LinearAlgebra.Complexification (ι → ℝ)) :
    (z • LinearMap.fst ℂ (ι → ℂ) (ι → ℂ) - LinearMap.snd ℂ (ι → ℂ) (ι → ℂ))
        (complexPairPi (ι := ι) u) =
      complexifyPi (ι := ι)
        ((z • LinearMap.fst ℂ (Q1.LinearAlgebra.Complexification (ι → ℝ))
            (Q1.LinearAlgebra.Complexification (ι → ℝ))
          - LinearMap.snd ℂ (Q1.LinearAlgebra.Complexification (ι → ℝ))
            (Q1.LinearAlgebra.Complexification (ι → ℝ))) u) := by
  simp [complexPairPi_apply]

/-- `pairComplex` 的 `complexPairPi` 重排与矩阵行对空间的复化一致。 -/
theorem map_pairComplex_eq_pairRowSpace {q : Type*} [Fintype q] [Fintype ι]
    (H HA : Matrix q ι ℝ) :
    (pairComplex (pairRowSpace H HA)).map
        (complexPairPi (ι := ι)).toLinearMap =
      pairRowSpace (H.map (algebraMap ℝ ℂ)) (HA.map (algebraMap ℝ ℂ)) := by
  rw [← map_complexifySubmodule_pairRowSpace (q := q) (k := ι) H HA]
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
theorem pi1_pairComplex_bridge {q : Type*} [Fintype q] [Fintype ι]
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
    refine ⟨LinearMap.fst ℂ (Q1.LinearAlgebra.Complexification (ι → ℝ))
        (Q1.LinearAlgebra.Complexification (ι → ℝ)) s,
      ⟨s, hs, rfl⟩, ?_⟩
    rw [← hxu, ← hsu]
    exact (pi1_complexPairPi (ι := ι) s).symm
  · rintro ⟨u, ⟨s, hs, hsu⟩, hxu⟩
    subst hsu
    exact ⟨complexPairPi s, ⟨s, hs, rfl⟩, by
      rw [← hxu]
      exact pi1_complexPairPi (ι := ι) s⟩

/-- 第二投影在坐标重排下不变。 -/
theorem pi2_pairComplex_bridge {q : Type*} [Fintype q] [Fintype ι]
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
    refine ⟨LinearMap.snd ℂ (Q1.LinearAlgebra.Complexification (ι → ℝ))
        (Q1.LinearAlgebra.Complexification (ι → ℝ)) s,
      ⟨s, hs, rfl⟩, ?_⟩
    rw [← hxu, ← hsu]
    exact (pi2_complexPairPi (ι := ι) s).symm
  · rintro ⟨u, ⟨s, hs, hsu⟩, hxu⟩
    subst hsu
    exact ⟨complexPairPi s, ⟨s, hs, rfl⟩, by
      rw [← hxu]
      exact pi2_complexPairPi (ι := ι) s⟩

/-- 方向投影在坐标重排下不变。 -/
theorem piLam_pairComplex_bridge {q : Type*} [Fintype q] [Fintype ι]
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
    refine ⟨(z • LinearMap.fst ℂ (Q1.LinearAlgebra.Complexification (ι → ℝ))
            (Q1.LinearAlgebra.Complexification (ι → ℝ))
        - LinearMap.snd ℂ (Q1.LinearAlgebra.Complexification (ι → ℝ))
            (Q1.LinearAlgebra.Complexification (ι → ℝ))) s,
      ⟨s, hs, rfl⟩, ?_⟩
    rw [← hxu, ← hsu]
    exact (piLam_complexPairPi (ι := ι) z s).symm
  · rintro ⟨u, ⟨s, hs, hsu⟩, hxu⟩
    subst hsu
    exact ⟨complexPairPi s, ⟨s, hs, rfl⟩, by
      rw [← hxu]
      exact piLam_complexPairPi (ι := ι) z s⟩

/-- 单射线性映射下的子空间包含关系可以回推。 -/
theorem submodule_map_le_map_iff_of_injective {R M N : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (hf : Function.Injective f) {U V : Submodule R M} :
    U.map f ≤ V.map f ↔ U ≤ V := by
  constructor
  · intro h x hx
    have hfx : f x ∈ V.map f := h ⟨x, hx, rfl⟩
    rcases hfx with ⟨y, hy, hyx⟩
    have : y = x := hf hyx
    simpa [this] using hy
  · intro h
    exact Submodule.map_mono h

/-- 实子空间包含关系可以回推到复化子空间。 -/
theorem complexifySubmodule_le_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {U V : Submodule ℝ E} :
    Q1.LinearAlgebra.Complexification.complexifySubmodule U ≤
      Q1.LinearAlgebra.Complexification.complexifySubmodule V ↔ U ≤ V := by
  constructor
  · intro h x hx
    have hmem : ((x, (0 : E)) : E × E) ∈
        Q1.LinearAlgebra.Complexification.complexifySubmodule U :=
      ⟨hx, U.zero_mem⟩
    exact (h hmem).1
  · intro h
    exact complexifySubmodule_mono h

end ComplexPairBridge

end Q1.Observer.MinimalOrder.Spectral
