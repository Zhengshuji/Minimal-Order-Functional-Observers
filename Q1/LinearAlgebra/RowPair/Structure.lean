import Mathlib
import Q1.LinearAlgebra.RowPair.Definitions

/-!
# 行对子空间的结构界（通用线性代数）

设 `W ≤ F × F`，`π₁, π₂` 是两个坐标投影，`π_λ(h,g)=λh-g`。
当 `π₂(W)≤π₁(W)` 且所有频率投影与 `π₁` 等维时，`π₁=π₂` 并得到
`dim W ≤ 2ω`；在代数闭域上，`ω>0` 时还有 `ω+1 ≤ dim W`。
这些结论只依赖子空间与投影，不依赖观测器系统数据。
-/

namespace Q1.LinearAlgebra.RowPair.Structure

open Module LinearMap
open Q1.LinearAlgebra.RowPair

variable {K F : Type*} [Field K] [AddCommGroup F] [Module K F]

/-- `π_λ(W)` 的成员刻画。 -/
theorem mem_piLam {lam : K} {W : Submodule K (F × F)} {x : F} :
    x ∈ piLam lam W ↔ ∃ p : F × F, p ∈ W ∧ lam • p.1 - p.2 = x := by
  rw [piLam, Submodule.mem_map]
  exact ⟨fun ⟨p, hp, hpx⟩ => ⟨p, hp, hpx⟩, fun ⟨p, hp, hpx⟩ => ⟨p, hp, hpx⟩⟩

/-- `dim W ≤ dim π₁(W) + dim π₂(W)`：`W` 嵌入两个投影的积。 -/
theorem finrank_le_pi1_add_pi2 [FiniteDimensional K F] (W : Submodule K (F × F)) :
    Module.finrank K ↥W ≤ Module.finrank K ↥(pi1 W) + Module.finrank K ↥(pi2 W) := by
  have hle : W ≤ (pi1 W).prod (pi2 W) := by
    rintro ⟨x, y⟩ hxy
    exact ⟨(Submodule.mem_map).mpr ⟨(x, y), hxy, rfl⟩,
      (Submodule.mem_map).mpr ⟨(x, y), hxy, rfl⟩⟩
  have hprod : Module.finrank K ↥((pi1 W).prod (pi2 W))
      = Module.finrank K ↥(pi1 W) + Module.finrank K ↥(pi2 W) := by
    rw [← Module.finrank_prod]
    exact LinearEquiv.finrank_eq (Submodule.prodEquiv (pi1 W) (pi2 W))
  calc Module.finrank K ↥W
      ≤ Module.finrank K ↥((pi1 W).prod (pi2 W)) := Submodule.finrank_mono hle
    _ = Module.finrank K ↥(pi1 W) + Module.finrank K ↥(pi2 W) := hprod

/-- 上界：`π₁(W)=π₂(W)` 时 `dim W ≤ 2ω`。 -/
theorem finrank_le_two_mul_of_pi1_eq_pi2 [FiniteDimensional K F]
    (W : Submodule K (F × F)) (h : pi1 W = pi2 W) :
    Module.finrank K ↥W ≤ 2 * Module.finrank K ↥(pi1 W) := by
  have hb := finrank_le_pi1_add_pi2 W
  rw [h] at hb
  calc Module.finrank K ↥W
      ≤ Module.finrank K ↥(pi2 W) + Module.finrank K ↥(pi2 W) := hb
    _ = 2 * Module.finrank K ↥(pi1 W) := by rw [h]; ring

/-- 下界 `ω+1≤dim W`：图 + 代数闭域上的特征值论证。 -/
theorem finrank_add_one_le_of_spectral [FiniteDimensional K F] [IsAlgClosed K]
    {W : Submodule K (F × F)} (hle : pi2 W ≤ pi1 W)
    (hω : 0 < Module.finrank K ↥(pi1 W))
    (hspec : ∀ lam : K,
      Module.finrank K ↥(piLam lam W) = Module.finrank K ↥(pi1 W)) :
    Module.finrank K ↥(pi1 W) + 1 ≤ Module.finrank K ↥W := by
  classical
  let φ : ↥W →ₗ[K] ↥(pi1 W) :=
    ((LinearMap.fst K F F).comp W.subtype).codRestrict (pi1 W)
      (fun x => (Submodule.mem_map).mpr ⟨x.val, x.property, rfl⟩)
  have hφ_coe : ∀ x : ↥W, (φ x : F) = x.val.1 := fun _ => rfl
  have hsurj : Function.Surjective φ := by
    rintro ⟨x, hx⟩
    obtain ⟨y, hy, hxy⟩ := (Submodule.mem_map).mp hx
    exact ⟨⟨y, hy⟩, Subtype.ext hxy⟩
  have hquot : Module.finrank K ↥(pi1 W) ≤ Module.finrank K ↥W := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    have htop : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
    rw [htop, finrank_top] at hrn
    omega
  by_contra hcon
  push Not at hcon
  have hdim : Module.finrank K ↥W = Module.finrank K ↥(pi1 W) := by omega
  have hinj : Function.Injective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj
  let e : ↥W ≃ₗ[K] ↥(pi1 W) := LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩
  have he_apply : ∀ x : ↥W, e x = φ x := fun x => LinearEquiv.ofBijective_apply φ x
  have he_fst : ∀ h : ↥(pi1 W), (e.symm h).val.1 = (h : F) := by
    intro h
    have h1 := congrArg (fun z : ↥(pi1 W) => (z : F)) (LinearEquiv.apply_symm_apply e h)
    rw [he_apply] at h1
    rw [hφ_coe] at h1
    exact h1
  let σF : ↥(pi1 W) →ₗ[K] F :=
    (LinearMap.snd K F F).comp (W.subtype.comp e.symm.toLinearMap)
  let σ : ↥(pi1 W) →ₗ[K] ↥(pi1 W) :=
    σF.codRestrict (pi1 W) (fun h => by
      have hmem : (e.symm h).val.2 ∈ pi2 W :=
        (Submodule.mem_map).mpr ⟨(e.symm h).val, (e.symm h).property, rfl⟩
      exact hle hmem)
  have hσ_coe : ∀ h : ↥(pi1 W), (σ h : F) = (e.symm h).val.2 := fun _ => rfl
  have hnt : Nontrivial ↥(pi1 W) := Module.finrank_pos_iff.mp hω
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue σ
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv_ne : v ≠ 0 := (Module.End.hasEigenvector_iff.mp hv).2
  have hv_eig : σ v = μ • v := hv.apply_eq_smul
  let w : ↥W := e.symm v
  have hw_ne : w ≠ 0 := fun hw => hv_ne ((e.symm.map_eq_zero_iff).mp hw)
  have hw_fst : w.val.1 = (v : F) := he_fst v
  have hw_snd : w.val.2 = (μ • v : F) := by
    have h1 := congrArg (fun z : ↥(pi1 W) => (z : F)) hv_eig
    rw [hσ_coe] at h1
    change (e.symm v).val.2 = μ • (v : F)
    rw [h1]
    rw [Submodule.coe_smul]
  let T : ↥W →ₗ[K] F := (μ • LinearMap.fst K F F - LinearMap.snd K F F).comp W.subtype
  have hTw : T w = 0 := by
    have h1 : T w = μ • w.val.1 - w.val.2 := rfl
    rw [h1, hw_fst, hw_snd]
    rw [sub_self]
  have hrangeT : piLam μ W = LinearMap.range T := by
    ext x
    rw [mem_piLam, LinearMap.mem_range]
    exact ⟨fun ⟨p, hp, hpx⟩ => ⟨⟨p, hp⟩, hpx⟩, fun ⟨⟨p, hp⟩, hpx⟩ => ⟨p, hp, hpx⟩⟩
  have hker : w ∈ LinearMap.ker T := LinearMap.mem_ker.mpr hTw
  have hntker : Nontrivial ↥(LinearMap.ker T) :=
    ⟨⟨⟨w, hker⟩, ⟨0, LinearMap.map_zero T⟩, fun h => hw_ne (congrArg Subtype.val h)⟩⟩
  have hrange_dim : Module.finrank K ↥(LinearMap.range T) = Module.finrank K ↥W := by
    rw [← hrangeT, hspec μ, ← hdim]
  have hkerzero : Module.finrank K ↥(LinearMap.ker T) = 0 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker T
    rw [hrange_dim] at hrn
    omega
  have hkerbot : LinearMap.ker T = ⊥ := (Submodule.finrank_eq_zero).mp hkerzero
  have hw0 : w = 0 := by
    have hwker : w ∈ LinearMap.ker T := hker
    rw [hkerbot] at hwker
    simpa using hwker
  exact hw_ne hw0

end Q1.LinearAlgebra.RowPair.Structure
