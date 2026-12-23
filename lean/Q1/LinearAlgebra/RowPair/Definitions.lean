import Q1.Tools.LinearAlgebra.RowSpace
import Q1.Tools.LinearAlgebra.Subsection01_Compression.RankIdentity.Auxiliary
import Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs.Auxiliary
import Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm.Auxiliary

/-!
# 02.01.02 子空间表示与投影条件：定义

行对映射 `ρ(u) = (uN, uAN)`、行对子空间、压缩行对空间 `W` 与投影
`π₁, π₂, π_λ, π_∞`。投影与行对子空间的定义复用公共线性代数库。
-/

namespace Q1.LinearAlgebra.RowPair

open Matrix

variable {K : Type*} [Field K]

/-- 行对映射 `ρ(u) = (u N, u A N)`。 -/
def pairRowMap {n k : Type*} [Fintype n] [Fintype k]
    (N : Matrix n k K) (A : Matrix n n K) :
    (n → K) →ₗ[K] ((k → K) × (k → K)) :=
  (Matrix.vecMulLinear N).prod (Matrix.vecMulLinear (A * N))

/-- 行对子空间 `T_pair = row [N, A N]`（乘积坐标）。 -/
abbrev pairRowSpace {q k : Type*} [Fintype q] [Fintype k]
    (H HA : Matrix q k K) : Submodule K ((k → K) × (k → K)) :=
  Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm.pairRowSpace H HA

/-- 行对子空间 `T_pair` 的 `N, A` 形式。 -/
abbrev pairSpace {n k : Type*} [Fintype n] [Fintype k]
    (N : Matrix n k K) (A : Matrix n n K) : Submodule K ((k → K) × (k → K)) :=
  pairRowSpace N (A * N)

/-- 第一投影 `π₁`。 -/
abbrev pi1 {F G : Type*} [AddCommGroup F] [Module K F] [AddCommGroup G] [Module K G]
    (W : Submodule K (F × G)) : Submodule K F :=
  Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm.pi1 W

/-- 第二投影 `π₂`。 -/
abbrev pi2 {F G : Type*} [AddCommGroup F] [Module K F] [AddCommGroup G] [Module K G]
    (W : Submodule K (F × G)) : Submodule K G :=
  Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm.pi2 W

/-- 方向 `λ` 的投影 `π_λ(h,g) = λ h - g`。 -/
abbrev piLam {F : Type*} [AddCommGroup F] [Module K F]
    (lam : K) (W : Submodule K (F × F)) : Submodule K F :=
  Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm.piLam lam W

/-- 无穷远投影 `π_∞ := π₁`。 -/
abbrev piInf {F G : Type*} [AddCommGroup F] [Module K F] [AddCommGroup G] [Module K G]
    (W : Submodule K (F × G)) : Submodule K F :=
  pi1 W

/-- 压缩行对空间 `W = row(ρ(L)) = row [H, H_A]`，其中 `H = L N`、`H_A = L A N`。 -/
def compressedPairSpace {q n k : Type*} [Fintype q] [Fintype n] [Fintype k]
    (L : Matrix q n K) (N : Matrix n k K) (A : Matrix n n K) :
    Submodule K ((k → K) × (k → K)) :=
  pairRowSpace (L * N) ((L * A) * N)

/-- `U = π₁(W)`。 -/
def projectionU {q n k : Type*} [Fintype q] [Fintype n] [Fintype k]
    (L : Matrix q n K) (N : Matrix n k K) (A : Matrix n n K) :
    Submodule K (k → K) :=
  pi1 (compressedPairSpace L N A)

end Q1.LinearAlgebra.RowPair
