import Q1.Tools.LinearAlgebra.Subsection03_Projections.StructureBound.RealComplex
import Q1.Tools.Complexification

/-! 迁移到 Section 02 工具层的谱下界工具，只保留 Section 02 所需的通用实/复形式。 -/

namespace Q1.Section02_EquivalentReformulation.Tools.SpectralLowerBound

open Module
open Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm
open Q1.Tools.LinearAlgebra.Subsection03_Projections.StructureBound
open Q1.Tools
open Q1.Tools.Complexification

theorem extension_lower_bound {a s t ω : ℕ} (h₁ : a ≤ ω) (h₂ : ω < s + t) :
    a + 1 - s ≤ t := by omega

/-- Bounds on the two fixed projections and the dimension of a nonzero
feasible extension. -/
theorem spectral_extension_bounds {F : Type*} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] {W₀ W : Submodule ℝ (F × F)}
    (hne : W₀ ≠ ⊥) (hsub : W₀ ≤ W) (hle : pi2 W ≤ pi1 W)
    (hspec : ∀ z : ℂ, finrank ℂ ↥(piLam z (pairComplex W)) =
      finrank ℂ ↥(pi1 (pairComplex W))) :
    finrank ℝ ↥(pi1 W₀ ⊔ pi2 W₀) ≤ finrank ℝ ↥(pi1 W) ∧
      finrank ℝ ↥(pi1 W) < finrank ℝ ↥W₀ + (finrank ℝ ↥W - finrank ℝ ↥W₀) := by
  have hdim := Submodule.finrank_mono hsub
  have hdim₀ : finrank ℝ ↥W₀ ≠ 0 := fun h => hne (Submodule.finrank_eq_zero.mp h)
  have hdim₂ := Submodule.finrank_mono hle
  have hsum := finrank_le_pi1_add_pi2 W
  have hpos : 0 < finrank ℝ ↥(pi1 W) := by omega
  have hfst : pi1 W₀ ≤ pi1 W := Submodule.map_mono hsub
  have hsnd : pi2 W₀ ≤ pi2 W := Submodule.map_mono hsub
  have hlower := (real_structure_bound hle hpos hspec).1
  exact ⟨Submodule.finrank_mono (sup_le hfst (hsnd.trans hle)), by omega⟩

/-- Relative dimension is bounded below by the combined fixed projection
dimension plus one, minus the dimension of the fixed space. -/
theorem spectral_extension_lower_bound {F : Type*} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] {W₀ W : Submodule ℝ (F × F)}
    (hne : W₀ ≠ ⊥) (hsub : W₀ ≤ W) (hle : pi2 W ≤ pi1 W)
    (hspec : ∀ z : ℂ, finrank ℂ ↥(piLam z (pairComplex W)) =
      finrank ℂ ↥(pi1 (pairComplex W))) :
    finrank ℝ ↥(pi1 W₀ ⊔ pi2 W₀) + 1 - finrank ℝ ↥W₀ ≤
      finrank ℝ ↥W - finrank ℝ ↥W₀ := by
  obtain ⟨h₁, h₂⟩ := spectral_extension_bounds hne hsub hle hspec
  exact extension_lower_bound h₁ h₂

section ComplexSpectral

variable {F : Type*} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]

/-- 在复谱界中统一使用普通乘积模结构。 -/
local instance (priority := 10000) instProdModule : Module ℂ (F × F) :=
  Prod.instModule

/-- 复域上的空间谱下界。 -/
theorem spectral_extension_lower_bound_complex
    {W₀ W : Submodule ℂ (F × F)}
    (hne : W₀ ≠ ⊥) (hsub : W₀ ≤ W)
    (hle : pi2 (K := ℂ) W ≤ pi1 (K := ℂ) W)
    (hspec : ∀ z : ℂ, finrank ℂ ↥(piLam (K := ℂ) z W) =
      finrank ℂ ↥(pi1 (K := ℂ) W)) :
    finrank ℂ ↥(pi1 (K := ℂ) W₀ ⊔ pi2 (K := ℂ) W₀) + 1 -
        finrank ℂ ↥W₀ ≤
      finrank ℂ ↥W - finrank ℂ ↥W₀ := by
  have hdim0 : finrank ℂ ↥W₀ ≠ 0 := fun h => hne (Submodule.finrank_eq_zero.mp h)
  have hdimW0 : finrank ℂ ↥W₀ ≤ finrank ℂ ↥W := Submodule.finrank_mono hsub
  have hWpos : 0 < finrank ℂ ↥W :=
    lt_of_lt_of_le (Nat.pos_of_ne_zero hdim0) hdimW0
  have hdim2 : finrank ℂ ↥(pi2 (K := ℂ) W) ≤ finrank ℂ ↥(pi1 (K := ℂ) W) :=
    Submodule.finrank_mono hle
  have hsum := Q1.Tools.LinearAlgebra.Subsection03_Projections.StructureBound.finrank_le_pi1_add_pi2 W
  have hpos : 0 < finrank ℂ ↥(pi1 (K := ℂ) W) := by omega
  have hfst : pi1 (K := ℂ) W₀ ≤ pi1 (K := ℂ) W := Submodule.map_mono hsub
  have hsnd : pi2 (K := ℂ) W₀ ≤ pi1 (K := ℂ) W := (Submodule.map_mono hsub).trans hle
  have hlower := (Q1.Tools.LinearAlgebra.Subsection03_Projections.StructureBound.structure_bound
    (K := ℂ) (F := F) hle hpos hspec).1
  have hsup : finrank ℂ ↥(pi1 (K := ℂ) W₀ ⊔ pi2 (K := ℂ) W₀) ≤
      finrank ℂ ↥(pi1 (K := ℂ) W) := Submodule.finrank_mono (sup_le hfst hsnd)
  omega

end ComplexSpectral

end Q1.Section02_EquivalentReformulation.Tools.SpectralLowerBound
