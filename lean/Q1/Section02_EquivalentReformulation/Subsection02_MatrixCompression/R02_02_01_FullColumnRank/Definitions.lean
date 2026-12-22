import Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion.Main
import Q1.Tools.LinearAlgebra.Subsection01_Compression.FullColumnRank.Main
import Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs.Main
import Q1.Section02_EquivalentReformulation.Tools.GeneralizedInverse
import Q1.Section02_EquivalentReformulation.Tools.PivotFactorization
import Q1.Tools.LinearAlgebra.RowSpace

/-! R02_02_01_FullColumnRank 的定义层。 -/

namespace Q1.Section02_EquivalentReformulation.Subsection02_MatrixCompression.FullColumnRank

open Matrix
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs
open Q1.Section02_EquivalentReformulation.Tools.GeneralizedInverse
variable {K : Type*} [Field K]

/-- 02.02.01.1：全列秩约化数据。`H = X * B`，`X` 列满秩（左逆 `XL`），
`B` 行满秩（右逆 `C`）。 -/
structure FullColumnRankReduction (K : Type*) [Field K] {q k : ℕ}
    (H : Matrix (Fin q) (Fin k) K) where
  omega : ℕ
  X : Matrix (Fin q) (Fin omega) K
  B : Matrix (Fin omega) (Fin k) K
  hH : H = X * B
  XL : Matrix (Fin omega) (Fin q) K
  hXL : XL * X = 1
  C : Matrix (Fin k) (Fin omega) K
  hBC : B * C = 1

/-- 由内逆恢复自由行：`R = [X_f B, G_f B] M_pair^†`。 -/
def recoveredFreeRows {r n k ω : ℕ}
    (Xf : Matrix (Fin r) (Fin ω) K) (Gf : Matrix (Fin r) (Fin ω) K)
    (B : Matrix (Fin ω) (Fin k) K) (Md : Matrix (Fin k ⊕ Fin k) (Fin n) K) :
    Matrix (Fin r) (Fin n) K :=
  Matrix.fromCols (Xf * B) (Gf * B) * Md

end Q1.Section02_EquivalentReformulation.Subsection02_MatrixCompression.FullColumnRank
