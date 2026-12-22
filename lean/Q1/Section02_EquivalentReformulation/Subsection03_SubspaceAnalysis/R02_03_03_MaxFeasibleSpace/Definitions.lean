import Q1.Section02_EquivalentReformulation.Tools.Observable
import Q1.Section02_EquivalentReformulation.Tools.PairBridge
import Q1.Tools.LinearAlgebra.RowSpace

/-! R02_03_03_MaxFeasibleSpace 的定义层。 -/

namespace Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.MaxFeasibleSpace

open Module Matrix
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm
open Q1.Section02_EquivalentReformulation.Tools.Observable
variable {K : Type*} [Field K]

/-- 02.03.03.1：有限观测滤过 `O_j`（矩阵形式）。 -/
def observableFilter {p n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (C : Matrix (Fin p) (Fin n) K) (j : ℕ) : Submodule K (Fin n → K) :=
  observableStage (Matrix.vecMulLinear A) (rowSpace C) j

/-- 02.03.03.3：最大可行行空间候选。 -/
def maxFeasiblePairSpace {p n k : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (C : Matrix (Fin p) (Fin n) K) (N : Matrix (Fin n) (Fin k) K) :
    Submodule K ((Fin k → K) × (Fin k → K)) :=
  matrixObservablePairs A C N

end Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.MaxFeasibleSpace
