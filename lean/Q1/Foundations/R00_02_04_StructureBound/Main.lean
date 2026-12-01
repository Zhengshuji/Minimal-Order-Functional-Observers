import Q1.Foundations.R00_01_02_CompressionCriterion.Main
import Q1.Foundations.R00_01_02_CompressionCriterion.Spectral
import Q1.Foundations.R00_02_02_Sandwich.Auxiliary
import Q1.Foundations.R00_02_04_StructureBound.Auxiliary

/-!
`Q1/Foundations/R00_02_04_StructureBound/Main.lean`

00.02.04：结论 7（结构界 `ω+1 ≤ dim W ≤ 2ω`）与推论 8（`π₁ = π₂` 且落在
`S = row(AN)` 中）。
-/

namespace Q1.Foundations.StructureBound

open Module LinearMap
open Matrix
open Q1.Foundations.RowSpaceForm
open Q1.Foundations.CompressionCriterion

variable {K : Type*} [Field K]

/-- **结论 7（结构界）**：设 `W` 满足代数条件、`ω = dim π₁(W) > 0`、谱条件对所有
`λ` 成立，则 `ω + 1 ≤ dim W ≤ 2ω`。 -/
theorem structure_bound {F : Type*} [AddCommGroup F] [Module K F]
    [FiniteDimensional K F] [IsAlgClosed K] {W : Submodule K (F × F)}
    (hle : pi2 W ≤ pi1 W)
    (hω : 0 < Module.finrank K ↥(pi1 W))
    (hspec : ∀ lam : K,
      Module.finrank K ↥(piLam lam W) = Module.finrank K ↥(pi1 W)) :
    Module.finrank K ↥(pi1 W) + 1 ≤ Module.finrank K ↥W ∧
      Module.finrank K ↥W ≤ 2 * Module.finrank K ↥(pi1 W) := by
  refine ⟨finrank_add_one_le_of_spectral hle hω hspec, ?_⟩
  have h0 := hspec 0
  exact finrank_le_two_mul_of_pi1_eq_pi2 W (pi1_eq_pi2_of_spectral hle h0)

/-- **推论 8（投影落在 S 中）**：若压缩对 `(H, H_A) = (LN, LAN)` 满足代数条件与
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
  exact Q1.Foundations.Sandwich.rowSpace_mul_le L (A * N)

end Q1.Foundations.StructureBound
