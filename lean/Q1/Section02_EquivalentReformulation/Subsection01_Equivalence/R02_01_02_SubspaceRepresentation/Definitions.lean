import Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm.Main
import Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs.Main
import Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion.Main
import Q1.Section02_EquivalentReformulation.Tools.PairBridge
import Q1.Tools.LinearAlgebra.RowSpace

/-! R02_01_02_SubspaceRepresentation 的定义层。 -/

namespace Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.SubspaceRepresentation

open Matrix Module LinearMap
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs
variable {K : Type*} [Field K]

/-- 02.01.02.1：行对映射 `ρ(u)=uM_pair`。 -/
def pairRowMap {n k : Type*} [Fintype n] [Fintype k]
    (N : Matrix n k K) (A : Matrix n n K) :
    ((n → K) →ₗ[K] (k ⊕ k → K)) :=
  rowMul (rowPairMatrix N A)

/-- 02.01.02.2：矩阵行对空间 `T_pair = row M_pair`。 -/
abbrev pairMatrixSpace {n k : Type*} [Fintype n] [Fintype k]
    (N : Matrix n k K) (A : Matrix n n K) : Submodule K (k ⊕ k → K) :=
  rowSpace (rowPairMatrix N A)

/-- 02.01.02.2：压缩行对空间 `W`（乘积坐标形式）。 -/
abbrev compressedPairSpace {q n k : Type*} [Fintype q] [Fintype n] [Fintype k]
    (L : Matrix q n K) (N : Matrix n k K) (A : Matrix n n K) :
    Submodule K ((k → K) × (k → K)) :=
  Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm.pairRowSpace
    (L * N) ((L * A) * N)

/-- 02.01.02.3：第一投影 `π_1`。 -/
abbrev pi1 {F G : Type*} [AddCommGroup F] [Module K F] [AddCommGroup G] [Module K G]
    (W : Submodule K (F × G)) : Submodule K F :=
  Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm.pi1 W

/-- 02.01.02.3：第二投影 `π_2`。 -/
abbrev pi2 {F G : Type*} [AddCommGroup F] [Module K F] [AddCommGroup G] [Module K G]
    (W : Submodule K (F × G)) : Submodule K G :=
  Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm.pi2 W

/-- 02.01.02.3：方向 `λ` 的投影 `π_λ`。 -/
abbrev piLam {F : Type*} [AddCommGroup F] [Module K F]
    (lam : K) (W : Submodule K (F × F)) : Submodule K F :=
  Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm.piLam lam W

/-- 02.01.02.3：`π_∞ := π_1`。 -/
abbrev piInf {F G : Type*} [AddCommGroup F] [Module K F] [AddCommGroup G] [Module K G]
    (W : Submodule K (F × G)) : Submodule K F :=
  pi1 W

/-- 02.01.02.3：`pairRowSpace` 的本地别名。 -/
abbrev pairRowSpace {q k : Type*} [Fintype q] [Fintype k]
    (H HA : Matrix q k K) : Submodule K ((k → K) × (k → K)) :=
  Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm.pairRowSpace H HA

/-- 02.01.02.4：`U = π_1(W)`。 -/
abbrev projectionU {q n k : Type*} [Fintype q] [Fintype n] [Fintype k]
    (L : Matrix q n K) (N : Matrix n k K) (A : Matrix n n K) :
    Submodule K (k → K) :=
  pi1 (compressedPairSpace L N A)

end Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.SubspaceRepresentation
