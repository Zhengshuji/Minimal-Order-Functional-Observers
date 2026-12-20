import Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.R02_01_02_SubspaceRepresentation.Main
import Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.R02_03_01_QuotientFreeRows.Main
import Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.R02_03_03_MaxFeasibleSpace.Main
import Q1.Section02_EquivalentReformulation.Tools.Observable
import Q1.Section00_EquivalentReformulation.Subsection01_Compression.R00_01_02_CompressionCriterion.Main

/-! 02.05.02：系统结构数据的 Section 02 接口。 -/

namespace Q1.Section02_EquivalentReformulation.Subsection05_RationalComplexity.SystemData

open Matrix
open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion
open Q1.Section00_EquivalentReformulation.Subsection03_Projections.RowSpaceForm
open Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.QuotientFreeRows
open Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.MaxFeasibleSpace
open Q1.Section02_EquivalentReformulation.Tools.Observable

/-- 02.05.02.1：系统结构数据的矩阵组及其结构关系。 -/
structure SystemStructuralData {n p r0 : ℕ}
    (A : Matrix (Fin n) (Fin n) ℚ) (C : Matrix (Fin p) (Fin n) ℚ)
    (L0 : Matrix (Fin r0) (Fin n) ℚ) where
  k : ℕ
  N : Matrix (Fin n) (Fin k) ℚ
  AN : Matrix (Fin n) (Fin k) ℚ
  H0 : Matrix (Fin r0) (Fin k) ℚ
  HA0 : Matrix (Fin r0) (Fin k) ℚ
  Mpair : Matrix (Fin n) (Fin k ⊕ Fin k) ℚ
  MpairInv : Matrix (Fin k ⊕ Fin k) (Fin n) ℚ
  ell : ℕ
  S : Submodule ℚ (Fin k → ℚ)
  BS : Matrix (Fin ell) (Fin k) ℚ
  rT : ℕ
  BT : Matrix (Fin rT) (Fin k ⊕ Fin k) ℚ
  rO : ℕ
  BO : Matrix (Fin rO) (Fin n) ℚ
  W0 : Submodule ℚ ((Fin k → ℚ) × (Fin k → ℚ))
  Wmax : Submodule ℚ ((Fin k → ℚ) × (Fin k → ℚ))
  hN : N.mulVecLin.range = (Matrix.fromRows (C * A) C).mulVecLin.ker
  hNrank : N.rank = k
  hAN : AN = A * N
  hH0 : H0 = L0 * N
  hHA0 : HA0 = L0 * (A * N)
  hMpair : Mpair = Matrix.fromCols N AN
  hMpairInv : Mpair * MpairInv * Mpair = Mpair
  hS : S = rowSpace AN
  hBS : rowSpace BS = S
  hBSrank : BS.rank = ell
  hBT : rowSpace BT = rowSpace Mpair
  hBTrk : BT.rank = rT
  hBO : rowSpace BO = matrixObservable A C
  hBOrk : BO.rank = rO
  hW0 : W0 = fixedRowPairSpace L0 N A
  hWmax : Wmax = maxFeasiblePairSpace A C N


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

end Q1.Section02_EquivalentReformulation.Subsection05_RationalComplexity.SystemData
