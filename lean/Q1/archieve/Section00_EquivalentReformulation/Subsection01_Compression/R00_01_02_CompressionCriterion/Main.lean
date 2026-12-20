import Q1.Section00_EquivalentReformulation.Subsection01_Compression.R00_01_02_CompressionCriterion.GcdCriterion
import Q1.Section00_EquivalentReformulation.Subsection01_Compression.R00_01_02_CompressionCriterion.Algebraic
import Q1.Section00_EquivalentReformulation.Subsection01_Compression.R00_01_02_CompressionCriterion.Spectral

/-!
Formalization of the Main Theorem of 00.01.02: the compression criterion for (5a) and (5b).
-/

namespace Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion

open Matrix

variable {K : Type*} [Field K]

/--
[Main Theorem] 压缩判据（00.01.02，Main Theorem）。

数学内容：设 `K` 为域，`C, CA : K^{p×n}`，`L, LA : K^{q×n}`，`N : K^{n×k}` 且
`col N = ker [CA; C]`；记 `H = L N`、`H_A = L A N`。则

1. (5a) 等价于压缩代数条件，且 (5a) 蕴涵 `H_A = F H`；
2. (5b) 等价于压缩谱条件，且 (5b) 蕴涵 `rank H_A = rank H`。

对应文档：00.01.02，Main Theorem。
-/
theorem compression_criterion {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k] [DecidableEq q]
    (C CA : Matrix p n K) (L LA : Matrix q n K) (N : Matrix n k K)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker) :
    (rawAlgebraic C CA L LA ↔ compressedAlgebraic (L * N) (LA * N)) ∧
      (rawAlgebraic C CA L LA → ∃ F : Matrix q q K, LA * N = F * (L * N)) ∧
      (rawSpectral C CA L LA ↔ compressedSpectral (L * N) (LA * N)) ∧
      (rawSpectral C CA L LA → (LA * N).rank = (L * N).rank) :=
  ⟨rawAlgebraic_iff_compressed C CA L LA N hN,
   claim2_factor C CA L LA N hN,
   rawSpectral_iff_compressed C CA L LA N hN,
   claim4_rank_eq C CA L LA N hN⟩

end Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion
