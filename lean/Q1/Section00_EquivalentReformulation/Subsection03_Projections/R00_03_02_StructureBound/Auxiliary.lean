import Q1.Section00_EquivalentReformulation.Subsection03_Projections.R00_03_01_RowSpaceForm.Auxiliary

/-!
`Q1/Section00_EquivalentReformulation/Subsection03_Projections/R00_03_02_StructureBound/Auxiliary.lean`

00.03.02 的通用引理层：`π_λ` 在 `λ = 0` 处是 `π₂`；代数条件 + `λ = 0` 的谱条件给出
`π₁ = π₂`；`W` 嵌入两个投影的积，故 `dim W ≤ dim π₁ + dim π₂`。
-/

namespace Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound

open Module LinearMap
open Q1.Section00_EquivalentReformulation.Subsection03_Projections.RowSpaceForm

variable {K F : Type*} [Field K] [AddCommGroup F] [Module K F]

/-- [Lemma] `π_λ` 的成员刻画：`x = λ h − g`，`(h, g) ∈ W`。 -/
theorem mem_piLam {lam : K} {W : Submodule K (F × F)} {x : F} :
    x ∈ piLam lam W ↔ ∃ p : F × F, p ∈ W ∧ lam • p.1 - p.2 = x := by
  rw [piLam, Submodule.mem_map]
  exact ⟨fun ⟨p, hp, hpx⟩ => ⟨p, hp, hpx⟩, fun ⟨p, hp, hpx⟩ => ⟨p, hp, hpx⟩⟩

/-- [Lemma] `λ = 0` 时 `π_λ = π₂`（差一个符号不影响子空间）。 -/
theorem piLam_zero (W : Submodule K (F × F)) : piLam 0 W = pi2 W := by
  rw [piLam, pi2, zero_smul, zero_sub]
  ext x
  constructor
  · rintro ⟨p, hp, hpx⟩
    exact ⟨-p, W.neg_mem hp, by simpa using hpx⟩
  · rintro ⟨p, hp, hpx⟩
    exact ⟨-p, W.neg_mem hp, by simpa using hpx⟩

/-- [Lemma] 两个同维数、有包含关系的子空间相等。 -/
theorem eq_of_le_of_finrank_eq {U₁ U₂ : Submodule K F} [FiniteDimensional K F]
    (h : U₂ ≤ U₁) (hdim : Module.finrank K ↥U₂ = Module.finrank K ↥U₁) : U₁ = U₂ :=
  (Submodule.eq_of_le_of_finrank_eq h hdim).symm

/-- [Lemma] 代数条件 + `λ = 0` 的谱条件推出 `π₁ = π₂`。 -/
theorem pi1_eq_pi2_of_le_of_finrank_eq {W : Submodule K (F × F)} [FiniteDimensional K F]
    (hle : pi2 W ≤ pi1 W) (hdim : Module.finrank K ↥(pi2 W) = Module.finrank K ↥(pi1 W)) :
    pi1 W = pi2 W :=
  eq_of_le_of_finrank_eq hle hdim

/-- [Lemma] 谱条件在 `λ = 0` 处给 `π₁ = π₂`。 -/
theorem pi1_eq_pi2_of_spectral [FiniteDimensional K F] {W : Submodule K (F × F)}
    (hle : pi2 W ≤ pi1 W)
    (h0 : Module.finrank K ↥(piLam 0 W) = Module.finrank K ↥(pi1 W)) :
    pi1 W = pi2 W := by
  have h : Module.finrank K ↥(pi2 W) = Module.finrank K ↥(pi1 W) := by
    rwa [piLam_zero] at h0
  exact pi1_eq_pi2_of_le_of_finrank_eq hle h

/-- [Lemma] `dim W ≤ dim π₁(W) + dim π₂(W)`（`W` 嵌入两个投影的积）。 -/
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

end Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound
