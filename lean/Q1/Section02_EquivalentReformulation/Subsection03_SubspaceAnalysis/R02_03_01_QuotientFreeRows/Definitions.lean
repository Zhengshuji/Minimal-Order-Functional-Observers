import Q1.Tools.LinearAlgebra.Subsection02_Subspaces.Sandwich.Main
import Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm.Main
import Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion.Main
import Q1.Tools.LinearAlgebra.RealComplexRank
import Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.R01_01_01_SystemModel.Main
import Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.R02_01_02_SubspaceRepresentation.Main
import Q1.Section02_EquivalentReformulation.Tools.PairBridge

/-! R02_03_01_QuotientFreeRows 的定义层。 -/

namespace Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.QuotientFreeRows

open Module LinearMap Matrix
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs
open Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm
open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel
open Q1.Section02_EquivalentReformulation.Tools.PairBridge
variable {K : Type*} [Field K]

/-- `compressedPairSpace` 的本地别名（指向 02.01.02 的正式定义）。 -/
abbrev compressedPairSpace {q n k : Type*} [Fintype q] [Fintype n] [Fintype k]
    (L : Matrix q n K) (N : Matrix n k K) (A : Matrix n n K) :
    Submodule K ((k → K) × (k → K)) :=
  Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.SubspaceRepresentation.compressedPairSpace
    (K := K) L N A

/-- 初始子空间 `W₀ = row(ρ(L₀))`，用乘积坐标写成 `pairRowSpace (L₀*N) (L₀*A*N)`。 -/
def fixedRowPairSpace {r0 n k : ℕ} (L0 : Matrix (Fin r0) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K) :
    Submodule K ((Fin k → K) × (Fin k → K)) :=
  pairRowSpace (L0 * N) ((L0 * A) * N)

/-- 目标子空间 `T_pair = row M_pair`，用乘积坐标写成 `pairRowSpace N (A*N)`。 -/
def targetPairSpace {n k : ℕ} (N : Matrix (Fin n) (Fin k) K)
    (A : Matrix (Fin n) (Fin n) K) :
    Submodule K ((Fin k → K) × (Fin k → K)) :=
  pairRowSpace N (A * N)

/-- 行对映射 `ρ` 的乘积坐标形式：`u ↦ (uN, uAN)`。 -/
def pairRowMapProd {n k : ℕ} (N : Matrix (Fin n) (Fin k) K)
    (A : Matrix (Fin n) (Fin n) K) :
    (Fin n → K) →ₗ[K] ((Fin k → K) × (Fin k → K)) :=
  (rowMul N).prod (rowMul (A * N))

/-- 可实现性：存在恰有 `r` 行的 `R` 使 `ρ(row L) = W`。 -/
def SubspaceRealization {r0 n k : ℕ} (L0 : Matrix (Fin r0) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K) (r : ℕ)
    (W : Submodule K ((Fin k → K) × (Fin k → K))) : Prop :=
  ∃ R : Matrix (Fin r) (Fin n) K,
    compressedPairSpace (Matrix.fromRows L0 R) N A = W

/-- 可行性（内蕴形式）：`W₀ ⊆ W ⊆ T_pair`，且 `W` 满足两条投影条件。 -/
def FeasibleSubspace {r0 n k : ℕ} (L0 : Matrix (Fin r0) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K)
    (W : Submodule K ((Fin k → K) × (Fin k → K))) : Prop :=
  fixedRowPairSpace L0 N A ≤ W ∧ W ≤ targetPairSpace N A ∧
    pi2 W ≤ pi1 W ∧
    ∀ lam : K, Module.finrank K ↥(piLam lam W) = Module.finrank K ↥(pi1 W)

/-- 相对维数 `t(W) = dim W - dim W₀`（在 `W₀ ≤ W` 时即 `dim(W/W₀)`）。 -/
noncomputable def relativeDimension {V : Type*} [AddCommGroup V] [Module K V]
    (W0 W : Submodule K V) : ℕ :=
  Module.finrank K ↥W - Module.finrank K ↥W0

/-- 最小自由行数 `t_min = q_min - r₀`；无可行设计时为 `⊤`。 -/
noncomputable def minFreeRows {n p r0 : ℕ} (D : SystemData n p r0) : WithTop ℕ :=
  qMin D - (r0 : WithTop ℕ)

/-- 可行子空间（由实自由行块实现）的最小相对维数；无可行设计时为 `⊤`。 -/
noncomputable def minRelativeDim {n p r0 k : ℕ} (D : SystemData n p r0)
    (N : Matrix (Fin n) (Fin k) ℝ) : WithTop ℕ :=
  Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel.minOfNatSet
    { t : ℕ | ∃ (r : ℕ) (R : Matrix (Fin r) (Fin n) ℝ),
        ValidRows D r R ∧
          relativeDimension (K := ℝ)
              (fixedRowPairSpace (K := ℝ) D.L0 N D.A)
              (compressedPairSpace (K := ℝ) (Matrix.fromRows D.L0 R) N D.A) = t }

end Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.QuotientFreeRows
