import Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.R02_01_02_SubspaceRepresentation.Statements

/-! R02_01_02_SubspaceRepresentation 的辅助引理。 -/

namespace Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.SubspaceRepresentation

open Matrix Module LinearMap
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs
variable {K : Type*} [Field K]

/-- 02.01.02.2：`row (L M_pair)` 与压缩行对空间 `W` 的坐标桥。 -/
theorem rowSpace_mul_rowPairMatrix_map {ι : Type*} [Fintype ι] {n k : ℕ}
    (L : Matrix ι (Fin n) K) (N : Matrix (Fin n) (Fin k) K)
    (A : Matrix (Fin n) (Fin n) K) :
    (rowSpace (L * rowPairMatrix N A)).map
        Q1.Section02_EquivalentReformulation.Tools.PairBridge.splitEquiv.toLinearMap
      = pairRowSpace (L * N) ((L * A) * N) :=
  Q1.Section02_EquivalentReformulation.Tools.PairBridge.rowSpace_mul_rowPairMatrix_map' L N A

end Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.SubspaceRepresentation
