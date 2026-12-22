import Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.R02_01_01_CompressionCriterion.Statements
import Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.R02_01_01_CompressionCriterion.Internal.Auxiliary

/-! R02_01_01_CompressionCriterion 的正文证明（Compression）。 -/

namespace Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.CompressionCriterion

open Matrix
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Section02_EquivalentReformulation.Tools.GeneralizedInverse
variable {K : Type*} [Field K]

/-- 02.01.01.1：秩恒等式。 -/
theorem rank_fromRows_eq_rank_add_rank_mul {m n p r : Type*}
    [Fintype m] [Fintype n] [Fintype p] [Fintype r]
    (P : Matrix m n K) (M : Matrix p n K) (N : Matrix n r K)
    (hN : N.mulVecLin.range = P.mulVecLin.ker) :
    (Matrix.fromRows P M).rank = P.rank + (M * N).rank :=
  Q1.Tools.LinearAlgebra.Subsection01_Compression.RankIdentity.rank_fromRows_eq_rank_add_rank_mul
    P M N hN

example : rank_fromRows_eq_rank_add_rank_mul_statement := @rank_fromRows_eq_rank_add_rank_mul

/-- 02.01.01.4：`(5a)` 的行空间形式。 -/
theorem rawAlgebraic_iff_rowSpace {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k]
    (C CA : Matrix p n K) (L LA : Matrix q n K) (N : Matrix n k K)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker) :
    Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion.rawAlgebraic
        C CA L LA ↔
      Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion.rowSpace
        (LA * N) ≤
      Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion.rowSpace
        (L * N) :=
  Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion.rawAlgebraic_iff_rowSpace
    C CA L LA N hN

example : rawAlgebraic_iff_rowSpace_statement := @rawAlgebraic_iff_rowSpace

/-- 02.01.01.5：`(5a)` 的矩阵因子化形式。 -/
theorem algFactor_iff_rowSpace {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k] [DecidableEq q]
    (C CA : Matrix p n K) (L LA : Matrix q n K) (N : Matrix n k K)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker) :
    Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion.rawAlgebraic
        C CA L LA ↔
      ∃ F : Matrix q q K, LA * N = F * (L * N) := by
  constructor
  · intro h
    exact Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion.claim2_factor
      C CA L LA N hN h
  · rintro ⟨F, hF⟩
    apply (rawAlgebraic_iff_rowSpace C CA L LA N hN).mpr
    rw [hF]
    exact Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion.rowSpace_mul_le F (L * N)

example : algFactor_iff_rowSpace_statement := @algFactor_iff_rowSpace

/-- 02.01.01.6：`(5b)` 的逐点秩形式。 -/
theorem rawSpectral_iff_pointwiseRank {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k]
    (C CA : Matrix p n K) (L LA : Matrix q n K) (N : Matrix n k K)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker) :
    Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion.rawSpectral
        C CA L LA ↔
      ∀ lam : K, (lam • (L * N) - LA * N).rank = (L * N).rank :=
  Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion.rawSpectral_iff_compressed
    C CA L LA N hN

example : rawSpectral_iff_pointwiseRank_statement := @rawSpectral_iff_pointwiseRank

/-- 02.01.01.7：`(5b)` 蕴涵 `rank H_A = rank H`。 -/
theorem rank_HA_eq_rank_H {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k]
    (C CA : Matrix p n K) (L LA : Matrix q n K) (N : Matrix n k K)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker)
    (h : Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion.rawSpectral
      C CA L LA) :
    (LA * N).rank = (L * N).rank :=
  Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion.rank_HA_eq_rank_H_of_rawSpectral
    C CA L LA N hN h

example : rank_HA_eq_rank_H_statement := @rank_HA_eq_rank_H

/-- 02.01.01.9：由底部块恢复 `L = [L_0; R]` 的完整压缩等式。 -/
theorem lift_compressed_data {r0 r n k : ℕ}
    (L0 : Matrix (Fin r0) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K)
    (Hf HAf : Matrix (Fin r) (Fin k) K)
    (Md : Matrix (Fin k ⊕ Fin k) (Fin n) K)
    (hMd : Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs.rowPairMatrix N A *
        Md * Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs.rowPairMatrix N A =
      Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs.rowPairMatrix N A)
    (hpair : rowSpace (Matrix.fromCols Hf HAf) ≤
      rowSpace (Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs.rowPairMatrix N A)) :
    let R := liftFreeRows Hf HAf Md
    (Matrix.fromRows L0 R) * N = Matrix.fromRows (L0 * N) Hf ∧
      (Matrix.fromRows L0 R) * A * N = Matrix.fromRows (L0 * A * N) HAf := by
  obtain ⟨hRN, hRAN⟩ := liftFreeRows_spec N A Hf HAf Md hMd hpair
  constructor
  · rw [Matrix.fromRows_mul, hRN]
  · rw [Matrix.fromRows_mul, Matrix.fromRows_mul, hRAN]

example : lift_compressed_data_statement := @lift_compressed_data

end Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.CompressionCriterion
