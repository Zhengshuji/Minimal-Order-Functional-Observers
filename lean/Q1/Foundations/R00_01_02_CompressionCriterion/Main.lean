import Q1.Foundations.R00_01_02_CompressionCriterion.Algebraic
import Q1.Foundations.R00_01_02_CompressionCriterion.Spectral

/-!
`Q1/Foundations/R00_01_02_CompressionCriterion/Main.lean`

00.01.02 的正式入口：压缩判据的四部分打包成一条定理。
-/

namespace Q1.Foundations.CompressionCriterion

open Matrix

variable {K : Type*} [Field K]

/-- **压缩判据（00.01.02 结论 2）**：设 `N` 的列张成 `ker [CA; C]`，则

1. (5a) `↔` 压缩代数条件，且 `⟹ H_A = F H`；
2. (5b) `↔` 压缩谱条件，且 `⟹ rank H_A = rank H`。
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
   fun h => exists_factor_of_rawAlgebraic C CA L LA N hN h,
   rawSpectral_iff_compressed C CA L LA N hN,
   fun h => rank_HA_eq_rank_H_of_rawSpectral C CA L LA N hN h⟩

end Q1.Foundations.CompressionCriterion
