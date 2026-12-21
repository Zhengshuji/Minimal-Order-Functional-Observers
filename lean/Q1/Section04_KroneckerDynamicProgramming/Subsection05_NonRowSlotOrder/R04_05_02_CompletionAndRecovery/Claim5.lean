import Mathlib
import Q1.Section04_KroneckerDynamicProgramming.Subsection05_NonRowSlotOrder.R04_05_01_OrderSpectrum.Main
import Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion.Algebraic

/-! 04.05.02：指定阶补行存在性的矩阵接口（由旧 06.03.04 的 claim5_exists_rows 拆出）。 -/

namespace Q1.Section04_KroneckerDynamicProgramming.Subsection05_NonRowSlotOrder.CompletionAndRecovery

open Matrix
open Module
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Section04_KroneckerDynamicProgramming.Subsection05_NonRowSlotOrder.OrderSpectrum

/-- **06.03.04 Claim 5（矩阵层）**：指定阶 `q` 的补行存在性，
直接由 06.03.02 的 `accepts_iff_has_matrix` 给出。 -/
theorem claim5_exists_rows {K : Type*} [Field K] {p r₀ q n m : ℕ}
    (model : OrderConvention) (Cy : Matrix (Fin p) (Fin n) K)
    (L₀ : Matrix (Fin r₀) (Fin n) K) (M : Matrix (Fin n) (Fin m) K)
    (W : Submodule K (Fin m → K)) (hA : rowSpace (L₀ * M) ≤ W)
    (hW : W ≤ rowSpace M) (hY : rowSpace Cy ≤ (Matrix.vecMulLinear M).ker)
    (hq : r₀ ≤ q) :
    acceptsDimension model (L₀.rank = r₀) ((Matrix.fromRows Cy L₀).rank = p + r₀)
        r₀ (finrank K ↥(rowSpace (L₀ * M))) (finrank K ↥W)
        (finrank K ↥(Matrix.vecMulLinear M).ker) p q ↔
      ∃ R : Matrix (Fin (q - r₀)) (Fin n) K,
        rowSpace (Matrix.fromRows L₀ R * M) = W ∧ matrixRankGuard model Cy L₀ R := by
  have hq' : q = r₀ + (q - r₀) := by omega
  rw [hq']
  rw [Nat.add_sub_cancel_left]
  exact accepts_iff_has_matrix model Cy L₀ M W hA hW hY


end Q1.Section04_KroneckerDynamicProgramming.Subsection05_NonRowSlotOrder.CompletionAndRecovery
