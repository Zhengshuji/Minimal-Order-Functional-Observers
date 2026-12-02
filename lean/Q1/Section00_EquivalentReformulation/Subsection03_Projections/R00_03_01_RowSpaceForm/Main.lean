import Q1.Section00_EquivalentReformulation.Subsection01_Compression.R00_01_02_CompressionCriterion.Definitions
import Q1.Section00_EquivalentReformulation.Subsection03_Projections.R00_03_01_RowSpaceForm.Auxiliary

/-!
Formalization of the Main Theorem of 00.03.01: the conditions (5a) and (5b) depend only on `W = row [H  H_A]`.
-/

namespace Q1.Section00_EquivalentReformulation.Subsection03_Projections.RowSpaceForm

open Module LinearMap
open Matrix
open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion

variable {K : Type*} [Field K]

/-- [Main Theorem] **结论 6（条件只依赖 W）**。对 `W = row [H  H_A]`：

1. `compressedAlgebraic H H_A`（即 (5a)）⟺ `π₂(W) ≤ π₁(W)`；
2. `compressedSpectral H H_A`（即 (5b)）⟺ 对每个 `λ`，`dim π_λ(W) = dim π₁(W)`。
-/
theorem conditions_via_W {q k : Type*} [Fintype q] [Fintype k]
    (H HA : Matrix q k K) :
    (compressedAlgebraic H HA ↔
      pi2 (pairRowSpace H HA) ≤ pi1 (pairRowSpace H HA)) ∧
    (compressedSpectral H HA ↔
      ∀ lam : K, Module.finrank K ↥(piLam lam (pairRowSpace H HA))
        = Module.finrank K ↥(pi1 (pairRowSpace H HA))) := by
  constructor
  · rw [compressedAlgebraic, rank_fromRows_eq_rank_iff, pi2_pairRowSpace, pi1_pairRowSpace]
  · constructor
    · intro h lam
      rw [piLam_pairRowSpace, pi1_pairRowSpace,
        ← rank_eq_finrank_rowSpace (lam • H - HA),
        ← rank_eq_finrank_rowSpace H]
      exact h lam
    · intro h lam
      have hlam := h lam
      rw [piLam_pairRowSpace, pi1_pairRowSpace,
        ← rank_eq_finrank_rowSpace (lam • H - HA),
        ← rank_eq_finrank_rowSpace H] at hlam
      exact hlam

end Q1.Section00_EquivalentReformulation.Subsection03_Projections.RowSpaceForm
