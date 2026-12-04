import Q1.Section00_EquivalentReformulation.Subsection03_Projections.R00_03_02_StructureBound.RealComplex

/-! 04.02.01 的谱下界。 -/

namespace Q1.Section04_MinimalOrder.Subsection02_SpectralBounds.SpectralBounds040201

theorem extension_lower_bound {a s t ω : ℕ} (h₁ : a ≤ ω) (h₂ : ω < s + t) :
    a + 1 - s ≤ t := by omega

open Module
open Q1.Section00_EquivalentReformulation.Subsection03_Projections.RowSpaceForm
open Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound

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

end Q1.Section04_MinimalOrder.Subsection02_SpectralBounds.SpectralBounds040201
