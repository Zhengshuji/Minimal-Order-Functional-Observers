import Q1.Section00_EquivalentReformulation.Subsection01_Compression.R00_01_02_CompressionCriterion.Main
import Q1.Section00_EquivalentReformulation.Subsection01_Compression.R00_01_02_CompressionCriterion.Spectral
import Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.R00_02_02_Sandwich.Auxiliary

/-!
`Q1/Section00_EquivalentReformulation/Subsection03_Projections/R00_03_02_StructureBound/Projection.lean`

00.03.02 的 Claim 3（推论 8）：可行时 `row H_A = row H`，且 `row H_A ≤ row(AN)`。
-/

namespace Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound

open Matrix
open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion

variable {K : Type*} [Field K]

/-- [Claim 3] 投影落在 `S` 中：若压缩对 `(H, H_A) = (LN, LAN)` 满足代数条件与
谱条件，则 `row H_A = row H`，且 `row H_A ≤ row (AN)`。 -/
theorem projections_eq_and_contained_S {q n k : Type*}
    [Fintype q] [Fintype n] [Fintype k] [DecidableEq n]
    (L : Matrix q n K) (A : Matrix n n K) (N : Matrix n k K)
    (hA : compressedAlgebraic (L * N) (L * A * N))
    (hS : compressedSpectral (L * N) (L * A * N)) :
    rowSpace (L * A * N) = rowSpace (L * N) ∧
      rowSpace (L * A * N) ≤ rowSpace (A * N) := by
  have hle : rowSpace (L * A * N) ≤ rowSpace (L * N) := by
    rw [compressedAlgebraic] at hA
    exact (rank_fromRows_eq_rank_iff (L * A * N) (L * N)).mp hA
  have hrank : (L * A * N).rank = (L * N).rank :=
    rank_eq_of_compressedSpectral (L * N) (L * A * N) hS
  have hfin : Module.finrank K ↥(rowSpace (L * A * N))
      = Module.finrank K ↥(rowSpace (L * N)) := by
    rw [← rank_eq_finrank_rowSpace, ← rank_eq_finrank_rowSpace]
    exact hrank
  refine ⟨Submodule.eq_of_le_of_finrank_eq hle hfin, ?_⟩
  rw [Matrix.mul_assoc]
  exact Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.Sandwich.rowSpace_mul_le L (A * N)

end Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound
