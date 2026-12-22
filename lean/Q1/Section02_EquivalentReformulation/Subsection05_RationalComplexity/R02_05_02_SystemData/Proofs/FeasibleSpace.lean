import Q1.Section02_EquivalentReformulation.Subsection05_RationalComplexity.R02_05_02_SystemData.Statements

/-! R02_05_02_SystemData 的正文证明（FeasibleSpace）。 -/

namespace Q1.Section02_EquivalentReformulation.Subsection05_RationalComplexity.SystemData

open Matrix
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm
open Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.QuotientFreeRows
open Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.MaxFeasibleSpace
open Q1.Section02_EquivalentReformulation.Tools.Observable
/-- 02.05.02.5：对系统结构数据中的核基，`W₀ ⊆ W_max` 等价于 `row L₀ ⊆ O`。 -/
theorem w0_subset_wmax_iff {p n k r0 : ℕ}
    (A : Matrix (Fin n) (Fin n) ℚ) (C : Matrix (Fin p) (Fin n) ℚ)
    (N : Matrix (Fin n) (Fin k) ℚ)
    (hN : N.mulVecLin.range = (Matrix.fromRows (C * A) C).mulVecLin.ker)
    (L0 : Matrix (Fin r0) (Fin n) ℚ) :
    fixedRowPairSpace L0 N A ≤ maxFeasiblePairSpace A C N ↔
      rowSpace L0 ≤ matrixObservable A C := by
  let ρ := observablePair (Matrix.vecMulLinear A) (Matrix.vecMulLinear N)
  have hpre : (matrixObservablePairs A C N).comap ρ = matrixObservable A C :=
    matrixObservablePairs_preimage A C N hN
  have hW0 : fixedRowPairSpace L0 N A = (rowSpace L0).map ρ := by
    simpa [fixedRowPairSpace, Matrix.mul_assoc, ρ] using pairRowSpace_eq_observablePair_map L0 A N
  constructor
  · intro h
    rw [hW0] at h
    have h' : rowSpace L0 ≤ (maxFeasiblePairSpace A C N).comap ρ :=
      (Submodule.map_le_iff_le_comap).mp h
    simpa [maxFeasiblePairSpace, hpre] using h'
  · intro h
    rw [hW0]
    exact Submodule.map_mono h

example : w0_subset_wmax_iff_statement := @w0_subset_wmax_iff

end Q1.Section02_EquivalentReformulation.Subsection05_RationalComplexity.SystemData
