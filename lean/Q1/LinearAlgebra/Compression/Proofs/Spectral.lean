import Q1.LinearAlgebra.Compression.Statements
import Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion.Spectral

/-! 02.01.01 §3.6–3.7 谱判据的逐点秩形式与压缩块秩相等。 -/

namespace Q1.LinearAlgebra.Compression

open Matrix
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion

/-- 02.01.01.6：`(5b)` 等价于对全部频率的逐点秩条件。 -/
theorem rawSpectral_iff_pointwiseRank {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k]
    (C CA : Matrix p n ℂ) (L LA : Matrix q n ℂ) (N : Matrix n k ℂ)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker) :
    rawSpectral C CA L LA ↔
      ∀ lam : ℂ, (pencil (L * N) (LA * N) lam).rank = (L * N).rank := by
  simpa only [pencil, Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion.compressedSpectral,
    Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion.SpectralCondition]
    using Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion.rawSpectral_iff_compressed
      C CA L LA N hN

example : rawSpectral_iff_pointwiseRank_statement := @rawSpectral_iff_pointwiseRank

/-- 02.01.01.7：`(5b)` 取零频率得到 `rank H_A = rank H`。 -/
theorem rank_HA_eq_rank_H_of_rawSpectral {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k]
    (C CA : Matrix p n ℂ) (L LA : Matrix q n ℂ) (N : Matrix n k ℂ)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker)
    (h : rawSpectral C CA L LA) :
    (LA * N).rank = (L * N).rank :=
  Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion.rank_HA_eq_rank_H_of_rawSpectral
    C CA L LA N hN h

example : rank_HA_eq_rank_H_of_rawSpectral_statement :=
  @rank_HA_eq_rank_H_of_rawSpectral

end Q1.LinearAlgebra.Compression
