import Q1.Section02_EquivalentReformulation.Subsection02_MatrixCompression.R02_02_02_TargetCoordinates.Statements

/-! R02_02_02_TargetCoordinates 的辅助引理。 -/

namespace Q1.Section02_EquivalentReformulation.Subsection02_MatrixCompression.TargetCoordinates

open Matrix
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs
open Q1.Tools.LinearAlgebra.Subsection03_Projections.StructureBound
open Q1.Section02_EquivalentReformulation.Tools.GeneralizedInverse
open Q1.Section02_EquivalentReformulation.Subsection02_MatrixCompression.FullColumnRank
variable {K : Type*} [Field K]

/-- 02.02.02.3 的存在性：`row (A N)` 有一组由自身行选出的基 `B_S`。 -/
theorem exists_target_row_basis {n k : ℕ}
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K) :
    ∃ B_S : Matrix (Fin (A * N).rank) (Fin k) K,
      B_S.rank = (A * N).rank ∧ rowSpace B_S = targetRowSpace N A := by
  classical
  let M : Matrix (Fin n) (Fin k) K := A * N
  have hspan : Module.finrank K (Submodule.span K (Set.range M.row)) = M.rank :=
    (Matrix.rank_eq_finrank_span_row M).symm
  obtain ⟨ρ, hρ, hLI⟩ :=
    Q1.Tools.LinearAlgebra.ZeroFreeRows.exists_injective_linearIndependent
      (K := K) (v := M.row) hspan
  let B_S : Matrix (Fin M.rank) (Fin k) K := M.submatrix ρ id
  have hrow : B_S.row = M.row ∘ ρ := by
    funext i
    rfl
  have hBrank : B_S.rank = M.rank := by
    rw [Matrix.rank_eq_finrank_span_row, hrow, finrank_span_eq_card hLI]
    simp
  refine ⟨B_S, ?_, ?_⟩
  · simpa [M] using hBrank
  · change rowSpace B_S = rowSpace M
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨ρ i, rfl⟩
    · rw [← rank_eq_finrank_rowSpace B_S, ← rank_eq_finrank_rowSpace M]
      exact hBrank

end Q1.Section02_EquivalentReformulation.Subsection02_MatrixCompression.TargetCoordinates
