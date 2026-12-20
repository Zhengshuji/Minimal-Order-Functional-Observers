import Q1.Section00_EquivalentReformulation.Subsection03_Projections.R00_03_01_RowSpaceForm.Corollary

/-!
`Q1/Section00_EquivalentReformulation/Subsection03_Projections/R00_03_02_StructureBound/Auxiliary.lean`

00.03.02 的通用引理层：`π_λ` 的成员刻画；`W` 嵌入两个投影的积，故 `dim W ≤ dim π₁ + dim π₂`。

`π₁ = π₂`（Corollary 1）与 `λ = 0` 处 `π_λ = π₂` 属 00.03.01，声明在
`R00_03_01_RowSpaceForm/Corollary.lean` 与 `.../Auxiliary.lean`；本条通过 import 复用。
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
