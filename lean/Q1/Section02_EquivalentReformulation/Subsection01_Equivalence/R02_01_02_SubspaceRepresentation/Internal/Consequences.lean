import Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.R02_01_02_SubspaceRepresentation.Statements
import Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.R02_01_02_SubspaceRepresentation.Internal.Auxiliary
import Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.R02_01_02_SubspaceRepresentation.Proofs.Projections

/-! R02_01_02_SubspaceRepresentation 的依赖正文目标的辅助引理。 -/

namespace Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.SubspaceRepresentation

open Matrix Module LinearMap
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs
variable {K : Type*} [Field K]

/-- 02.01.02.7：有限域上的完整投影等式，含 `U`。 -/
theorem pi1_eq_pi2_eq_pilambda_eq_U' {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k] [DecidableEq q]
    (C CA : Matrix p n K) (L : Matrix q n K) (N : Matrix n k K) (A : Matrix n n K)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker)
    (hA : rawAlgebraic C CA L (L * A)) (hB : rawSpectral C CA L (L * A)) :
    pi1 (compressedPairSpace L N A) =
        pi2 (compressedPairSpace L N A) ∧
      ∀ lam : K, piLam lam (compressedPairSpace L N A) = projectionU L N A := by
  have h := pi1_eq_pi2_eq_pilambda_eq_U C CA L (L * A) N hN hA hB
  simpa [compressedPairSpace, projectionU] using h

end Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.SubspaceRepresentation
