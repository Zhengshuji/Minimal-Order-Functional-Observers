import Q1.Section02_EquivalentReformulation.Tools.SpectralLowerBound
import Q1.Section02_EquivalentReformulation.Tools.GraphExpansion
import Q1.Section02_EquivalentReformulation.Tools.GraphTightness
import Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm.Main
import Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.R01_01_01_SystemModel.Main
import Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.R02_03_01_QuotientFreeRows.Main

/-! R02_04_02_SpectralTightness 的定义层。 -/

namespace Q1.Section02_EquivalentReformulation.Subsection04_MinimalOrder.SpectralTightness

open Module Matrix
open Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm
open Q1.Tools.LinearAlgebra.Subsection03_Projections.StructureBound
open Q1.Tools
open Q1.Tools.Complexification
open Q1.Section02_EquivalentReformulation.Tools.GraphExpansion
open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel
open Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.QuotientFreeRows
variable {K : Type*} [Field K]

/-- 02.04.02.1：规定行投影与目标空间 `W₀`。 -/
abbrev fixedPairSpace {q n k : ℕ} (L0 : Matrix (Fin q) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K) :
    Submodule K ((Fin k → K) × (Fin k → K)) :=
  pairRowSpace (L0 * N) (L0 * (A * N))

/-- 02.04.02.1：目标空间 `E = U₀ + V₀` 的维数 `a`。 -/
noncomputable def targetDimension {F : Type*} [AddCommGroup F] [Module K F]
    (W0 : Submodule K (F × F)) : ℕ :=
  Module.finrank K ↥(pi1 W0 ⊔ pi2 W0)

/-- 02.04.02.1：固定行空间的维数 `s₀`。 -/
noncomputable def fixedDimension {F : Type*} [AddCommGroup F] [Module K F]
    (W0 : Submodule K (F × F)) : ℕ :=
  Module.finrank K ↥W0

/-- 02.04.02.6：实图空间 `W(G,b) = {(h, Gh + αb) : h ∈ E, α ∈ ℝ}`。 -/
def graphSubspace {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : E →ₗ[ℝ] E) (b : E) : Submodule ℝ (E × E) :=
  Submodule.span ℝ (Set.range (fun p : E × ℝ => (p.1, G p.1 + p.2 • b)))

/-- 02.04.02.7：图扩张的显式秩条件 `rank [zI - G, b]`（无坐标形式）。
对有限维实空间 `E`，它与任意实基下的复矩阵 `[zI-G  b]` 的秩一致。 -/
noncomputable def graphRank {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : E →ₗ[ℝ] E) (b : E) (z : ℂ) : ℕ :=
  Module.finrank ℂ ↥(((z • LinearMap.id - complexifyLinear G).range) ⊔
    Submodule.span ℂ ({((b, 0) : Complexification E)} : Set (Complexification E)))

section RealProjectionTightness
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

local instance (priority := 10000) :
    Module ℂ (Complexification E × Complexification E) := Prod.instModule

def FeasiblePairSpace (W0 T W : Submodule ℝ (E × E)) : Prop :=
  W0 ≤ W ∧ W ≤ T ∧ pi2 W ≤ pi1 W ∧
    ∀ z : ℂ, Module.finrank ℂ ↥(piLam z (pairComplex W)) =
      Module.finrank ℂ ↥(pi1 (pairComplex W))
end RealProjectionTightness

end Q1.Section02_EquivalentReformulation.Subsection04_MinimalOrder.SpectralTightness
