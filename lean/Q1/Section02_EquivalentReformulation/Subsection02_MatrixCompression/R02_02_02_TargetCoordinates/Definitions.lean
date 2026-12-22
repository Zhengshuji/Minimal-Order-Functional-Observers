import Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion.Main
import Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs.Main
import Q1.Tools.LinearAlgebra.Subsection03_Projections.StructureBound.Projection
import Q1.Tools.LinearAlgebra.Subsection03_Projections.StructureBound.CoordinateChange
import Q1.Section02_EquivalentReformulation.Subsection02_MatrixCompression.R02_02_01_FullColumnRank.Main
import Q1.Section02_EquivalentReformulation.Tools.GeneralizedInverse
import Q1.Section02_EquivalentReformulation.Tools.PivotFactorization
import Q1.Tools.LinearAlgebra.BasisExtraction
import Q1.Tools.LinearAlgebra.RowSpace

/-! R02_02_02_TargetCoordinates 的定义层。 -/

namespace Q1.Section02_EquivalentReformulation.Subsection02_MatrixCompression.TargetCoordinates

open Matrix
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs
open Q1.Tools.LinearAlgebra.Subsection03_Projections.StructureBound
open Q1.Section02_EquivalentReformulation.Tools.GeneralizedInverse
open Q1.Section02_EquivalentReformulation.Subsection02_MatrixCompression.FullColumnRank
variable {K : Type*} [Field K]

/-- 02.02.02.1：目标行空间 `S = row (A * N)`。 -/
def targetRowSpace {n k : Type*} [Fintype n] [Fintype k]
    (N : Matrix n k K) (A : Matrix n n K) : Submodule K (k → K) :=
  rowSpace (A * N)

/-! ## 02.02.02.2 行空间落在 `S` 中 -/

end Q1.Section02_EquivalentReformulation.Subsection02_MatrixCompression.TargetCoordinates
