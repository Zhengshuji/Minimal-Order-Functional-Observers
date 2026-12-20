import Mathlib
import Q1.Section04_KroneckerDynamicProgramming.Subsection02_DualRepresentationAndGeometricReduction.R04_02_01_LineBundlesAndDuality.Main

/-! 04.02.02 的零化子与对偶范围接口；由旧 06.01.02 抽象线性代数部分迁入。 -/

namespace Q1.Section04_KroneckerDynamicProgramming.Subsection02_DualRepresentationAndGeometricReduction.OriginalFeasibilityDual

open Module
open Q1.Section04_KroneckerDynamicProgramming.Subsection02_DualRepresentationAndGeometricReduction.LineBundlesAndDuality

theorem finrank_dualAnnihilator {K : Type*} [Field K] {E : Type*} [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] (M : Submodule K E) :
    finrank K M.dualAnnihilator = finrank K E - finrank K M := by
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq M
  omega

theorem le_dualAnnihilator_iff {K : Type*} [Field K] {E : Type*} [AddCommGroup E]
    [Module K E] (W₀ : Submodule K (Module.Dual K E)) (M : Submodule K E) :
    W₀ ≤ M.dualAnnihilator ↔ M ≤ W₀.dualCoannihilator :=
  Submodule.le_dualAnnihilator_iff_le_dualCoannihilator (U := W₀) (V := M)

theorem dim_dualAnnihilator_section (a es : List ℕ)
    (M : Submodule ℚ (Fin (sectionDimension a) → ℚ))
    (hM : finrank ℚ M = sectionDimension es) :
    finrank ℚ M.dualAnnihilator = (a.sum + a.length) - sectionDimension es := by
  rw [finrank_dualAnnihilator, hM, sectionDimension_eq_sum_add_length]
  simp

/-- 满射的对偶像等于核的零化子。 -/
theorem range_dualMap_eq_dualAnnihilator_ker {K : Type*} [Field K]
    {E : Type*} [AddCommGroup E] [Module K E]
    {F : Type*} [AddCommGroup F] [Module K F]
    (q : E →ₗ[K] F) (hq : Function.Surjective q) :
    q.dualMap.range = q.ker.dualAnnihilator :=
  LinearMap.range_dualMap_eq_dualAnnihilator_ker_of_surjective q hq

/-- 对偶像的维数 = `dim E − dim ker q`，与 `finrank_section_quotient` 同一恒等式。 -/
theorem finrank_range_dualMap_eq {K : Type*} [Field K]
    {E : Type*} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    {F : Type*} [AddCommGroup F] [Module K F]
    (q : E →ₗ[K] F) (hq : Function.Surjective q) :
    finrank K q.dualMap.range = finrank K E - finrank K q.ker := by
  rw [range_dualMap_eq_dualAnnihilator_ker q hq, finrank_dualAnnihilator]

end Q1.Section04_KroneckerDynamicProgramming.Subsection02_DualRepresentationAndGeometricReduction.OriginalFeasibilityDual
