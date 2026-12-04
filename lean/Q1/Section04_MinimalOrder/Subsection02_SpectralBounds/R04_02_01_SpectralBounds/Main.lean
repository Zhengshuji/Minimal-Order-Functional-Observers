import Q1.Section04_MinimalOrder.Subsection01_MinimalOrderTheorem.R04_01_01_MinimalOrderTheorem.Main
import Q1.Section00_EquivalentReformulation.Subsection03_Projections.R00_03_02_StructureBound.RealComplex

/-! 04.02.01 的谱下界。 -/

namespace Q1.Section04_MinimalOrder.Subsection02_SpectralBounds.SpectralBounds040201
open Q1.Section04_MinimalOrder.Subsection01_MinimalOrderTheorem.MinimalOrder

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


/-- `L₀` 的行对空间包含在 `[L₀;R]` 的行对空间中。 -/
theorem pairRowSpace_fromRows_left_le {r0 r n k : ℕ}
    (L0 : Matrix (Fin r0) (Fin n) ℝ) (R : Matrix (Fin r) (Fin n) ℝ)
    (N : Matrix (Fin n) (Fin k) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    pairRowSpace (L0 * N) (L0 * A * N) ≤
      pairRowSpace (Matrix.fromRows L0 R * N) (Matrix.fromRows L0 R * A * N) := by
  rw [pairRowSpace, pairRowSpace]
  apply Submodule.span_mono
  rintro p ⟨i, rfl⟩
  refine ⟨Sum.inl i, ?_⟩
  ext j <;> simp [Matrix.fromRows_apply_inl]

/-- 矩阵形式的空间谱下界（`W₀` 来自固定行，`W` 来自 `[L₀;R]`）。 -/
theorem spectral_lower_bound_pairRowSpace {r0 r n k : ℕ}
    (L0 : Matrix (Fin r0) (Fin n) ℝ) (R : Matrix (Fin r) (Fin n) ℝ)
    (N : Matrix (Fin n) (Fin k) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hne : pairRowSpace (L0 * N) (L0 * A * N) ≠ ⊥)
    (hle : pi2 (K := ℝ)
      (pairRowSpace (Matrix.fromRows L0 R * N) (Matrix.fromRows L0 R * A * N)) ≤
      pi1 (K := ℝ)
        (pairRowSpace (Matrix.fromRows L0 R * N) (Matrix.fromRows L0 R * A * N)))
    (hspec : ∀ z : ℂ,
      finrank ℂ ↥(piLam (K := ℂ) z
        (Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound.pairComplex
          (pairRowSpace (Matrix.fromRows L0 R * N) (Matrix.fromRows L0 R * A * N))))
        = finrank ℂ ↥(pi1 (K := ℂ)
          (Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound.pairComplex
            (pairRowSpace (Matrix.fromRows L0 R * N) (Matrix.fromRows L0 R * A * N))))) :
    finrank ℝ ↥(pi1 (K := ℝ) (pairRowSpace (L0 * N) (L0 * A * N)) ⊔
        pi2 (K := ℝ) (pairRowSpace (L0 * N) (L0 * A * N))) + 1 -
        finrank ℝ ↥(pairRowSpace (L0 * N) (L0 * A * N)) ≤
      relativeDim (K := ℝ)
        (pairRowSpace (Matrix.fromRows L0 R * N) (Matrix.fromRows L0 R * A * N))
        (pairRowSpace (L0 * N) (L0 * A * N)) := by
  have hsub := pairRowSpace_fromRows_left_le L0 R N A
  have h := spectral_extension_lower_bound (F := Fin k → ℝ) hne hsub hle hspec
  simpa [relativeDim] using h

end Q1.Section04_MinimalOrder.Subsection02_SpectralBounds.SpectralBounds040201
