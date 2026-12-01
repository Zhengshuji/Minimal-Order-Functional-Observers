import Q1.Foundations.R00_02_03_RowSpaceForm.Auxiliary

/-!
`Q1/Foundations/R00_02_04_StructureBound/Auxiliary.lean`

00.02.04 的辅助层：
`π_λ` 在 `λ = 0` 处是 `π₂`；代数条件 + `λ = 0` 的谱条件给出 `π₁ = π₂`；
上界 `dim W ≤ dim π₁ + dim π₂`；下界 `ω + 1 ≤ dim W`（复特征值论证）。
-/

namespace Q1.Foundations.StructureBound

open Module LinearMap
open Q1.Foundations.RowSpaceForm

variable {K F : Type*} [Field K] [AddCommGroup F] [Module K F]

/-- `π_λ` 的成员刻画：`x = λ h − g`，`(h, g) ∈ W`。 -/
theorem mem_piLam {lam : K} {W : Submodule K (F × F)} {x : F} :
    x ∈ piLam lam W ↔ ∃ p : F × F, p ∈ W ∧ lam • p.1 - p.2 = x := by
  rw [piLam, Submodule.mem_map]
  exact ⟨fun ⟨p, hp, hpx⟩ => ⟨p, hp, hpx⟩, fun ⟨p, hp, hpx⟩ => ⟨p, hp, hpx⟩⟩

/-- `λ = 0` 时 `π_λ = π₂`（差一个符号不影响子空间）。 -/
theorem piLam_zero (W : Submodule K (F × F)) : piLam 0 W = pi2 W := by
  rw [piLam, pi2, zero_smul, zero_sub]
  ext x
  constructor
  · rintro ⟨p, hp, hpx⟩
    exact ⟨-p, W.neg_mem hp, by simpa using hpx⟩
  · rintro ⟨p, hp, hpx⟩
    exact ⟨-p, W.neg_mem hp, by simpa using hpx⟩

/-- 两个同维数、有包含关系的子空间相等。 -/
theorem eq_of_le_of_finrank_eq {U₁ U₂ : Submodule K F} [FiniteDimensional K F]
    (h : U₂ ≤ U₁) (hdim : Module.finrank K ↥U₂ = Module.finrank K ↥U₁) : U₁ = U₂ :=
  (Submodule.eq_of_le_of_finrank_eq h hdim).symm

/-- 代数条件 + `λ = 0` 的谱条件推出 `π₁ = π₂`。 -/
theorem pi1_eq_pi2_of_le_of_finrank_eq {W : Submodule K (F × F)} [FiniteDimensional K F]
    (hle : pi2 W ≤ pi1 W) (hdim : Module.finrank K ↥(pi2 W) = Module.finrank K ↥(pi1 W)) :
    pi1 W = pi2 W :=
  eq_of_le_of_finrank_eq hle hdim

/-- 谱条件在 `λ = 0` 处给 `π₁ = π₂`。 -/
theorem pi1_eq_pi2_of_spectral [FiniteDimensional K F] {W : Submodule K (F × F)}
    (hle : pi2 W ≤ pi1 W)
    (h0 : Module.finrank K ↥(piLam 0 W) = Module.finrank K ↥(pi1 W)) :
    pi1 W = pi2 W := by
  have h : Module.finrank K ↥(pi2 W) = Module.finrank K ↥(pi1 W) := by
    rwa [piLam_zero] at h0
  exact pi1_eq_pi2_of_le_of_finrank_eq hle h

/-- `dim W ≤ dim π₁(W) + dim π₂(W)`（`W` 嵌入两个投影的积）。 -/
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

/-- 上界：`π₁ = π₂` 时 `dim W ≤ 2ω`。 -/
theorem finrank_le_two_mul_of_pi1_eq_pi2 [FiniteDimensional K F]
    (W : Submodule K (F × F)) (h : pi1 W = pi2 W) :
    Module.finrank K ↥W ≤ 2 * Module.finrank K ↥(pi1 W) := by
  have hb := finrank_le_pi1_add_pi2 W
  rw [h] at hb
  calc Module.finrank K ↥W ≤ Module.finrank K ↥(pi2 W) + Module.finrank K ↥(pi2 W) := hb
    _ = 2 * Module.finrank K ↥(pi1 W) := by rw [h]; ring

/-- **下界 `ω + 1 ≤ dim W`**：图 + 复特征值论证。 -/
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
  have hφ_coe : ∀ x : ↥W, (φ x : F) = x.val.1 := fun x => rfl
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
    simpa [hφ_coe] using h1
  let σF : ↥(pi1 W) →ₗ[K] F :=
    (LinearMap.snd K F F).comp (W.subtype.comp e.symm.toLinearMap)
  let σ : ↥(pi1 W) →ₗ[K] ↥(pi1 W) :=
    σF.codRestrict (pi1 W) (fun h => by
      have hmem : (e.symm h).val.2 ∈ pi2 W :=
        (Submodule.mem_map).mpr ⟨(e.symm h).val, (e.symm h).property, rfl⟩
      exact hle hmem)
  have hσ_coe : ∀ h : ↥(pi1 W), (σ h : F) = (e.symm h).val.2 := fun h => rfl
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
    simpa [w, σF, hσ_coe] using h1
  let T : ↥W →ₗ[K] F := (μ • LinearMap.fst K F F - LinearMap.snd K F F).comp W.subtype
  have hTw : T w = 0 := by
    have h1 : T w = μ • w.val.1 - w.val.2 := rfl
    rw [h1, hw_fst, hw_snd]
    simp
  have hrangeT : piLam μ W = LinearMap.range T := by
    ext x
    rw [mem_piLam, LinearMap.mem_range]
    exact ⟨fun ⟨p, hp, hpx⟩ => ⟨⟨p, hp⟩, hpx⟩, fun ⟨⟨p, hp⟩, hpx⟩ => ⟨p, hp, hpx⟩⟩
  have hker : w ∈ LinearMap.ker T := LinearMap.mem_ker.mpr hTw
  have hntker : Nontrivial ↥(LinearMap.ker T) :=
    ⟨⟨⟨w, hker⟩, ⟨0, LinearMap.map_zero T⟩, fun h => hw_ne (congrArg Subtype.val h)⟩⟩
  have hpos : 0 < Module.finrank K ↥(LinearMap.ker T) := Module.finrank_pos_iff.mpr hntker
  have hrn := LinearMap.finrank_range_add_finrank_ker T
  have hrange_dim : Module.finrank K ↥(LinearMap.range T) = Module.finrank K ↥W := by
    rw [← hrangeT, hspec μ, ← hdim]
  omega

end Q1.Foundations.StructureBound
