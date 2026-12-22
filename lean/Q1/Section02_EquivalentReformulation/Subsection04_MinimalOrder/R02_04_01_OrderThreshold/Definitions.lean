import Q1.Section02_EquivalentReformulation.Tools.MinimalOrder.Main
import Q1.Tools.LinearAlgebra.RowSpace
import Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.R02_03_01_QuotientFreeRows.Main
import Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.R02_01_02_SubspaceRepresentation.Main
import Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion.Main
import Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.R02_03_03_MaxFeasibleSpace.Main
import Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm.Main

/-! R02_04_01_OrderThreshold 的定义层。 -/

namespace Q1.Section02_EquivalentReformulation.Subsection04_MinimalOrder.OrderThreshold

open Matrix Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.QuotientFreeRows
open Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.MaxFeasibleSpace
open Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm
variable {K : Type*} [Field K]

/-- 自由行数为 `r` 的判定（使用 Section02 工具层的接口）。 -/
abbrev freeDEC {p r0 n : ℕ} (C : Matrix (Fin p) (Fin n) K)
    (A : Matrix (Fin n) (Fin n) K) (L0 : Matrix (Fin r0) (Fin n) K) (r : ℕ) : Prop :=
  Q1.Section02_EquivalentReformulation.Tools.MinimalOrder.DEC C A L0 r

/-- 总行数为 `q` 的判定；与原问题的 `DEC(q)` 对齐。 -/
def totalDEC {p r0 n : ℕ} (C : Matrix (Fin p) (Fin n) K)
    (A : Matrix (Fin n) (Fin n) K) (L0 : Matrix (Fin r0) (Fin n) K) (q : ℕ) : Prop :=
  ∃ hq : r0 ≤ q, freeDEC C A L0 (q - r0)

/-- 02.04.01.4：最小自由行数，按无解取 `+∞` 的口径写成 `WithTop ℕ`。 -/
noncomputable def tMin {p r0 n : ℕ} (C : Matrix (Fin p) (Fin n) K)
    (A : Matrix (Fin n) (Fin n) K) (L0 : Matrix (Fin r0) (Fin n) K) : WithTop ℕ := by
  classical
  exact
    if h : ∃ r, freeDEC C A L0 r then
      (Q1.Section02_EquivalentReformulation.Tools.MinimalOrder.minFreeRows
        C A L0 h : WithTop ℕ)
    else ⊤

/-- 02.04.01.1：最大目标维数 `m = dim(W_max / W₀)`，无可行解时取 `+∞`。 -/
noncomputable def targetRelativeDim {p r0 n k : ℕ}
    (C : Matrix (Fin p) (Fin n) K) (A : Matrix (Fin n) (Fin n) K)
    (L0 : Matrix (Fin r0) (Fin n) K) (N : Matrix (Fin n) (Fin k) K) : WithTop ℕ := by
  classical
  exact
    if _h : ∃ r, freeDEC C A L0 r then
      (Q1.Section02_EquivalentReformulation.Tools.MinimalOrder.relativeDim
        (Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.MaxFeasibleSpace.maxFeasiblePairSpace A C N)
        (fixedRowPairSpace L0 N A) : WithTop ℕ)
    else ⊤

/-- 02.04.01.1：在存在可行解时，把目标维数取为自然数版本。 -/
noncomputable def targetRelativeDimNat {p r0 n k : ℕ}
    (C : Matrix (Fin p) (Fin n) K) (A : Matrix (Fin n) (Fin n) K)
    (L0 : Matrix (Fin r0) (Fin n) K) (N : Matrix (Fin n) (Fin k) K)
    (h : ∃ r, freeDEC C A L0 r) : ℕ :=
  Q1.Section02_EquivalentReformulation.Tools.MinimalOrder.relativeDim
    (maxFeasiblePairSpace A C N) (fixedRowPairSpace L0 N A)

end Q1.Section02_EquivalentReformulation.Subsection04_MinimalOrder.OrderThreshold
