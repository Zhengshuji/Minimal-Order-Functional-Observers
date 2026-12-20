import Q1.Section00_EquivalentReformulation.Subsection03_Projections.R00_03_01_RowSpaceForm.Auxiliary

/-!
`Q1/Section00_EquivalentReformulation/Subsection03_Projections/R00_03_01_RowSpaceForm/Corollary.lean`

00.03.01 的 Corollary 1（投影空间相同）：代数条件与 `λ = 0` 处的谱条件给出 `π₁(W) = π₂(W)`。
-/

namespace Q1.Section00_EquivalentReformulation.Subsection03_Projections.RowSpaceForm

open Module LinearMap

variable {K F : Type*} [Field K] [AddCommGroup F] [Module K F]

/-- [Lemma] 两个同维数、有包含关系的子空间相等。 -/
theorem eq_of_le_of_finrank_eq {U₁ U₂ : Submodule K F} [FiniteDimensional K F]
    (h : U₂ ≤ U₁) (hdim : Module.finrank K ↥U₂ = Module.finrank K ↥U₁) : U₁ = U₂ :=
  (Submodule.eq_of_le_of_finrank_eq h hdim).symm

/-- [Lemma] 代数条件加上 `dim π₂ = dim π₁` 推出 `π₁ = π₂`。 -/
theorem pi1_eq_pi2_of_le_of_finrank_eq {W : Submodule K (F × F)} [FiniteDimensional K F]
    (hle : pi2 W ≤ pi1 W) (hdim : Module.finrank K ↥(pi2 W) = Module.finrank K ↥(pi1 W)) :
    pi1 W = pi2 W :=
  eq_of_le_of_finrank_eq hle hdim

/-- [Corollary 1] 代数条件与 `λ = 0` 处的谱条件给出 `π₁(W) = π₂(W)`。 -/
theorem pi1_eq_pi2_of_spectral [FiniteDimensional K F] {W : Submodule K (F × F)}
    (hle : pi2 W ≤ pi1 W)
    (h0 : Module.finrank K ↥(piLam 0 W) = Module.finrank K ↥(pi1 W)) :
    pi1 W = pi2 W := by
  have h : Module.finrank K ↥(pi2 W) = Module.finrank K ↥(pi1 W) := by
    rwa [piLam_zero] at h0
  exact pi1_eq_pi2_of_le_of_finrank_eq hle h

end Q1.Section00_EquivalentReformulation.Subsection03_Projections.RowSpaceForm
