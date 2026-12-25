import Mathlib
import Q1.LinearAlgebra.Complexification
import Q1.LinearAlgebra.RealPairComplex.Definitions
import Q1.LinearAlgebra.RowPair.Definitions
import Q1.LinearAlgebra.RowPair.Internal.Projections
import Q1.LinearAlgebra.RowPair.Structure

/-!
# 实行对子空间的复化

把 `(E × E)` 的实子空间 `W` 复化并重排坐标到 `Complexification E × Complexification E`，
保持第一、第二投影与维数；在代数闭域上的复结构界下得到实空间谱结构界。
-/

namespace Q1.LinearAlgebra.RealPairComplex

open Module LinearMap
open Q1.LinearAlgebra
open Q1.LinearAlgebra.RowPair
open Q1.LinearAlgebra.Complexification

variable {E F : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]

/-- 复化与像交换：`(W.map f)ℂ = (Wℂ).map fℂ`。 -/
theorem complexifySubmodule_map (W : Submodule ℝ E) (f : E →ₗ[ℝ] F) :
    Complexification.complexifySubmodule (W.map f)
      = (Complexification.complexifySubmodule W).map (complexifyLinear f) := by
  ext p
  constructor
  · rintro ⟨hp1, hp2⟩
    obtain ⟨x, hxW, hx⟩ := Submodule.mem_map.mp hp1
    obtain ⟨y, hyW, hy⟩ := Submodule.mem_map.mp hp2
    refine ⟨(x, y), ⟨hxW, hyW⟩, ?_⟩
    ext <;> simp [complexifyLinear, hx, hy]
  · rintro ⟨q, hq, rfl⟩
    exact ⟨Submodule.mem_map.mpr ⟨q.1, hq.1, rfl⟩,
      Submodule.mem_map.mpr ⟨q.2, hq.2, rfl⟩⟩

/-- 复化保持子空间包含关系。 -/
theorem complexifySubmodule_mono {W V : Submodule ℝ E} (h : W ≤ V) :
    Complexification.complexifySubmodule W ≤ Complexification.complexifySubmodule V := by
  rintro ⟨p1, p2⟩ ⟨hp1, hp2⟩
  exact ⟨h hp1, h hp2⟩

section ComplexPair

/-- 目标直积使用标准直积模结构。 -/
local instance complexPairModuleProof : Module ℂ (Complexification E × Complexification F) :=
  Prod.instModule

@[simp] theorem complexifyProdEquiv_apply (p : Complexification (E × F)) :
    complexifyProdEquiv (E := E) (F := F) p =
      ((p.1.1, p.2.1), (p.1.2, p.2.2)) := rfl

/-- 成员刻画：实部、虚部分别属于 `W`。 -/
theorem mem_pairComplex (W : Submodule ℝ (E × E))
    (p : Complexification E × Complexification E) :
    p ∈ pairComplex W ↔ (p.1.1, p.2.1) ∈ W ∧ (p.1.2, p.2.2) ∈ W := by
  constructor
  · intro hp
    simp only [pairComplex, Submodule.mem_map] at hp
    obtain ⟨r, hr, rfl⟩ := hp
    exact hr
  · intro hp
    simp only [pairComplex, Submodule.mem_map]
    exact ⟨((p.1.1, p.2.1), (p.1.2, p.2.2)), hp, rfl⟩

/-- 复化保持第一投影。 -/
theorem pi1_pairComplex (W : Submodule ℝ (E × E)) :
    pi1 (K := ℂ) (pairComplex W) =
      Complexification.complexifySubmodule (pi1 (K := ℝ) W) := by
  ext p
  constructor
  · intro hp
    simp only [pi1, Submodule.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    have hq' := (mem_pairComplex W q).mp hq
    constructor
    · exact Submodule.mem_map.mpr ⟨(q.1.1, q.2.1), hq'.1, rfl⟩
    · exact Submodule.mem_map.mpr ⟨(q.1.2, q.2.2), hq'.2, rfl⟩
  · rintro ⟨hp1, hp2⟩
    simp only [pi1, Submodule.mem_map] at hp1 hp2
    obtain ⟨x, hx, hxp⟩ := hp1
    obtain ⟨y, hy, hyp⟩ := hp2
    simp only [pi1, Submodule.mem_map]
    refine ⟨((x.1, y.1), (x.2, y.2)), ?_, ?_⟩
    · exact (mem_pairComplex W _).mpr ⟨hx, hy⟩
    · exact Prod.ext hxp hyp

/-- 复化保持第二投影。 -/
theorem pi2_pairComplex (W : Submodule ℝ (E × E)) :
    pi2 (K := ℂ) (pairComplex W) =
      Complexification.complexifySubmodule (pi2 (K := ℝ) W) := by
  ext p
  constructor
  · intro hp
    simp only [pi2, Submodule.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    have hq' := (mem_pairComplex W q).mp hq
    constructor
    · exact Submodule.mem_map.mpr ⟨(q.1.1, q.2.1), hq'.1, rfl⟩
    · exact Submodule.mem_map.mpr ⟨(q.1.2, q.2.2), hq'.2, rfl⟩
  · rintro ⟨hp1, hp2⟩
    simp only [pi2, Submodule.mem_map] at hp1 hp2
    obtain ⟨x, hx, hxp⟩ := hp1
    obtain ⟨y, hy, hyp⟩ := hp2
    simp only [pi2, Submodule.mem_map]
    refine ⟨((x.1, y.1), (x.2, y.2)), ?_, ?_⟩
    · exact (mem_pairComplex W _).mpr ⟨hx, hy⟩
    · exact Prod.ext hxp hyp

/-- `pairComplex W` 与 `complexifySubmodule W` 的复线性等价（重排坐标）。 -/
noncomputable def pairComplexEquiv (W : Submodule ℝ (E × E)) :
    ↥(pairComplex W) ≃ₗ[ℂ]
      ↥(Complexification.complexifySubmodule W) where
  toFun p :=
    ⟨((p.val.1.1, p.val.2.1), (p.val.1.2, p.val.2.2)),
      (mem_pairComplex W p.val).mp p.property⟩
  invFun q :=
    ⟨((q.val.1.1, q.val.2.1), (q.val.1.2, q.val.2.2)),
      (mem_pairComplex W _).mpr ⟨q.property.1, q.property.2⟩⟩
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext <;> rfl
  map_add' _ _ := by ext <;> rfl
  map_smul' _ _ := by ext <;> rfl

/-- 复化重排保持复维数。 -/
theorem finrank_pairComplex [FiniteDimensional ℝ E]
    (W : Submodule ℝ (E × E)) :
    Module.finrank ℂ ↥(pairComplex W) = Module.finrank ℝ ↥W := by
  rw [(pairComplexEquiv W).finrank_eq]
  exact Complexification.finrank_complexifySubmodule W

end ComplexPair

/-- 实数据/复谱结构界。 -/
theorem real_structure_bound [FiniteDimensional ℝ E]
    {W : Submodule ℝ (E × E)}
    (hle : pi2 (K := ℝ) W ≤ pi1 (K := ℝ) W)
    (hω : 0 < Module.finrank ℝ ↥(pi1 (K := ℝ) W))
    (hspec : ∀ z : ℂ, Module.finrank ℂ ↥(piLam (K := ℂ) z (pairComplex W)) =
      Module.finrank ℂ ↥(pi1 (K := ℂ) (pairComplex W))) :
    Module.finrank ℝ ↥(pi1 (K := ℝ) W) + 1 ≤ Module.finrank ℝ ↥W ∧
      Module.finrank ℝ ↥W ≤ 2 * Module.finrank ℝ ↥(pi1 (K := ℝ) W) := by
  letI : Module ℂ (Complexification E × Complexification E) := Prod.instModule
  haveI : FiniteDimensional ℂ (Complexification E) :=
    Module.Finite.of_restrictScalars_finite ℝ ℂ (Complexification E)
  have hleC : pi2 (K := ℂ) (pairComplex W) ≤ pi1 (K := ℂ) (pairComplex W) := by
    rw [pi2_pairComplex, pi1_pairComplex]
    exact complexifySubmodule_mono hle
  have hωC : 0 < Module.finrank ℂ ↥(pi1 (K := ℂ) (pairComplex W)) := by
    rw [pi1_pairComplex, Complexification.finrank_complexifySubmodule]
    exact hω
  have hb1 := Q1.LinearAlgebra.RowPair.Structure.finrank_add_one_le_of_spectral
    (K := ℂ) (F := Complexification E) hleC hωC hspec
  have h12 : pi1 (K := ℂ) (pairComplex W) = pi2 (K := ℂ) (pairComplex W) := by
    apply pi1_eq_pi2_of_spectral hleC
    simpa [piLam_zero] using hspec 0
  have hb2 := Q1.LinearAlgebra.RowPair.Structure.finrank_le_two_mul_of_pi1_eq_pi2
    (K := ℂ) (pairComplex W) h12
  have hdim1 : Module.finrank ℂ ↥(pi1 (K := ℂ) (pairComplex W)) =
      Module.finrank ℝ ↥(pi1 (K := ℝ) W) := by
    rw [pi1_pairComplex, Complexification.finrank_complexifySubmodule]
  have hdimW : Module.finrank ℂ ↥(pairComplex W) = Module.finrank ℝ ↥W :=
    finrank_pairComplex W
  constructor
  · calc Module.finrank ℝ ↥(pi1 (K := ℝ) W) + 1
        = Module.finrank ℂ ↥(pi1 (K := ℂ) (pairComplex W)) + 1 := by rw [hdim1]
      _ ≤ Module.finrank ℂ ↥(pairComplex W) := hb1
      _ = Module.finrank ℝ ↥W := hdimW
  · calc Module.finrank ℝ ↥W
        = Module.finrank ℂ ↥(pairComplex W) := hdimW.symm
      _ ≤ 2 * Module.finrank ℂ ↥(pi1 (K := ℂ) (pairComplex W)) := hb2
      _ = 2 * Module.finrank ℝ ↥(pi1 (K := ℝ) W) := by rw [hdim1]

end Q1.LinearAlgebra.RealPairComplex
