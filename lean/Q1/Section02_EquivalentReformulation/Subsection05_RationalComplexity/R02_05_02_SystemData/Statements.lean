import Q1.Section02_EquivalentReformulation.Subsection05_RationalComplexity.R02_05_02_SystemData.Definitions

/-! R02_05_02_SystemData 的独立命题（初步迁移）。 -/

namespace Q1.Section02_EquivalentReformulation.Subsection05_RationalComplexity.SystemData

open Matrix
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm
open Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.QuotientFreeRows
open Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.MaxFeasibleSpace
open Q1.Section02_EquivalentReformulation.Tools.Observable
/--
02.05.02.5 $W_0$ 的检验。

原声明注释：02.05.02.5：对系统结构数据中的核基，`W₀ ⊆ W_max` 等价于 `row L₀ ⊆ O`。

形式化约定：`w0_subset_wmax_iff_statement` 与原定理共享完整类型，变量、实例与假设由 `∀` 显式绑定；该声明只表达本条目已形式化的版本。

覆盖范围：本轮为 Section 02 初步结构迁移；原条目的完整边界与语义复核见 [Section 02 迁移记录](../../../../lean/docs/Section02迁移记录.md)。
-/
abbrev w0_subset_wmax_iff_statement : Prop :=
  ∀ {p n k r0 : ℕ}
    (A : Matrix (Fin n) (Fin n) ℚ) (C : Matrix (Fin p) (Fin n) ℚ)
    (N : Matrix (Fin n) (Fin k) ℚ)
    (hN : N.mulVecLin.range = (Matrix.fromRows (C * A) C).mulVecLin.ker)
    (L0 : Matrix (Fin r0) (Fin n) ℚ),
    fixedRowPairSpace L0 N A ≤ maxFeasiblePairSpace A C N ↔
      rowSpace L0 ≤ matrixObservable A C

end Q1.Section02_EquivalentReformulation.Subsection05_RationalComplexity.SystemData
