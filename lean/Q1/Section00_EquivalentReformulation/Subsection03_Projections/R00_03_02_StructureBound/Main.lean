import Q1.Section00_EquivalentReformulation.Subsection03_Projections.R00_03_02_StructureBound.RealComplex
import Q1.Section00_EquivalentReformulation.Subsection03_Projections.R00_03_02_StructureBound.Bound
import Q1.Section00_EquivalentReformulation.Subsection03_Projections.R00_03_02_StructureBound.Projection

/-!
Formalization of the Main Theorem of 00.03.02: the structure bound `ω + 1 ≤ dim W ≤ 2ω`.
-/

namespace Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound

open Module LinearMap
open Q1.Section00_EquivalentReformulation.Subsection03_Projections.RowSpaceForm

variable {K : Type*} [Field K]

/-- [Main Theorem] **结构界**：设 `W` 满足代数条件、`ω = dim π₁(W) > 0`、谱条件对所有
`λ` 成立，则 `ω + 1 ≤ dim W ≤ 2ω`。 -/
theorem structure_bound {F : Type*} [AddCommGroup F] [Module K F]
    [FiniteDimensional K F] [IsAlgClosed K] {W : Submodule K (F × F)}
    (hle : pi2 W ≤ pi1 W)
    (hω : 0 < Module.finrank K ↥(pi1 W))
    (hspec : ∀ lam : K,
      Module.finrank K ↥(piLam lam W) = Module.finrank K ↥(pi1 W)) :
    Module.finrank K ↥(pi1 W) + 1 ≤ Module.finrank K ↥W ∧
      Module.finrank K ↥W ≤ 2 * Module.finrank K ↥(pi1 W) := by
  refine ⟨finrank_add_one_le_of_spectral hle hω hspec, ?_⟩
  have h0 := hspec 0
  exact finrank_le_two_mul_of_pi1_eq_pi2 W (pi1_eq_pi2_of_spectral hle h0)

end Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound
