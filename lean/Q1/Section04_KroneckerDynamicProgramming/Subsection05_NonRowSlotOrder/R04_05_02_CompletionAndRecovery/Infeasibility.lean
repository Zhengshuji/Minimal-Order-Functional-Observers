import Mathlib
import Q1.Section04_KroneckerDynamicProgramming.Subsection05_NonRowSlotOrder.R04_05_01_OrderSpectrum.Main

/-!
# Infeasibility for the non-row-slot conventions

The order-spectrum matrix interface says that a matrix witness exists exactly
when some dimension in the DP dimension set satisfies the corresponding
`acceptsDimension` interval condition.  Here we record the contrapositive:
if no dimension satisfies the input rank and interval conditions, no matrix
witness can exist.
-/

namespace Q1.Section04_KroneckerDynamicProgramming.Subsection05_NonRowSlotOrder.CompletionAndRecovery

open Matrix Module
open Q1.Section04_KroneckerDynamicProgramming.Subsection05_NonRowSlotOrder.OrderSpectrum
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion

/-- Existence of a matrix witness is equivalent to the negation of the
accepted-dimension condition. -/
theorem not_has_bounded_matrix_iff_not_acceptsDimension {K : Type*} [Field K]
    {p r₀ r n m : ℕ} (model : OrderConvention)
    (Cy : Matrix (Fin p) (Fin n) K) (L₀ : Matrix (Fin r₀) (Fin n) K)
    (M : Matrix (Fin n) (Fin m) K)
    (feasible : Submodule K (Fin m → K) → Prop) (dimensions : Finset ℕ)
    (hY : rowSpace Cy ≤ (Matrix.vecMulLinear M).ker)
    (hDims : ∀ w, w ∈ dimensions ↔
      ∃ W : Submodule K (Fin m → K), feasible W ∧
        rowSpace (L₀ * M) ≤ W ∧ W ≤ rowSpace M ∧ finrank K ↥W = w) :
    ¬ (r₀ + r ≤ n ∧ ∃ w ∈ dimensions,
      acceptsDimension model (L₀.rank = r₀)
        ((Matrix.fromRows Cy L₀).rank = p + r₀)
        r₀ (finrank K ↥(rowSpace (L₀ * M))) w
        (finrank K ↥(Matrix.vecMulLinear M).ker) p (r₀ + r)) ↔
    ¬ (r₀ + r ≤ n ∧ ∃ W : Submodule K (Fin m → K), feasible W ∧
      rowSpace (L₀ * M) ≤ W ∧ W ≤ rowSpace M ∧
      ∃ R : Matrix (Fin r) (Fin n) K,
        rowSpace (Matrix.fromRows L₀ R * M) = W ∧
          matrixRankGuard model Cy L₀ R) := by
  rw [accepts_reachable_iff_has_bounded_matrix model Cy L₀ M feasible dimensions hY hDims]

/-- If no dimension satisfies the input rank and interval conditions, no
matrix witness can exist (Claim 3.4). -/
theorem no_matrix_witness_of_no_acceptsDimension {K : Type*} [Field K]
    {p r₀ r n m : ℕ} (model : OrderConvention)
    (Cy : Matrix (Fin p) (Fin n) K) (L₀ : Matrix (Fin r₀) (Fin n) K)
    (M : Matrix (Fin n) (Fin m) K)
    (feasible : Submodule K (Fin m → K) → Prop) (dimensions : Finset ℕ)
    (hY : rowSpace Cy ≤ (Matrix.vecMulLinear M).ker)
    (hDims : ∀ w, w ∈ dimensions ↔
      ∃ W : Submodule K (Fin m → K), feasible W ∧
        rowSpace (L₀ * M) ≤ W ∧ W ≤ rowSpace M ∧ finrank K ↥W = w)
    (hno : ∀ w ∈ dimensions,
      ¬ acceptsDimension model (L₀.rank = r₀)
        ((Matrix.fromRows Cy L₀).rank = p + r₀)
        r₀ (finrank K ↥(rowSpace (L₀ * M))) w
        (finrank K ↥(Matrix.vecMulLinear M).ker) p (r₀ + r)) :
    ¬ (r₀ + r ≤ n ∧ ∃ W : Submodule K (Fin m → K), feasible W ∧
      rowSpace (L₀ * M) ≤ W ∧ W ≤ rowSpace M ∧
      ∃ R : Matrix (Fin r) (Fin n) K,
        rowSpace (Matrix.fromRows L₀ R * M) = W ∧
          matrixRankGuard model Cy L₀ R) := by
  rw [← not_has_bounded_matrix_iff_not_acceptsDimension model Cy L₀ M feasible
    dimensions hY hDims]
  rintro ⟨_, w, hw, hacc⟩
  exact hno w hw hacc

end Q1.Section04_KroneckerDynamicProgramming.Subsection05_NonRowSlotOrder.CompletionAndRecovery
