import Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.R00_02_02_Sandwich.Sandwich
import Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.R00_02_02_Sandwich.RankConverse

/-!
Formalization of the Main Theorem of 00.02.02: the compressed row space of `L = [L₀; R]` is exactly an intermediate subspace `W₀ ⊆ W ⊆ T` with `dim (W / W₀) ≤ r`.
-/

set_option linter.unnecessarySimpa false

namespace Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.Sandwich

open Module LinearMap
open Matrix
open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion

variable {K : Type*} [Field K]

/--
[Main Theorem] 夹逼与可实现性（00.02.02，Main Theorem）。

数学内容：设 `K` 为域，`M = [N  A N]`，`W₀ = row (L₀ M)`，`W = row [H  H_A]`，
其中 `H = L N`、`H_A = L A N`、`L = [L₀; R]`。则

1. 对任意 `R`（`r` 行），`W₀ ⊆ W ⊆ row M` 且 `dim W ≤ dim W₀ + r`；
2. 反之，若 `W₀ ⊆ W ⊆ row M` 且 `dim W ≤ dim W₀ + r`，则存在恰有 `r` 行的 `R`
   使 `row ([L₀;R] M) = W`。

对应文档：00.02.02，Main Theorem。
-/
theorem sandwich_criterion {r0 r n m : ℕ} (L0 : Matrix (Fin r0) (Fin n) K)
    (M : Matrix (Fin n) (Fin m) K) :
    (∀ R : Matrix (Fin r) (Fin n) K,
      rowSpace (L0 * M) ≤ rowSpace (Matrix.fromRows L0 R * M) ∧
      rowSpace (Matrix.fromRows L0 R * M) ≤ rowSpace M ∧
      Module.finrank K ↥(rowSpace (Matrix.fromRows L0 R * M))
        ≤ Module.finrank K ↥(rowSpace (L0 * M)) + r ∧
      (∀ w : Fin m → K, w ∈ rowSpace M → ∃ u : Fin n → K, Matrix.vecMul u M = w)) ∧
    (∀ W : Submodule K (Fin m → K),
      rowSpace (L0 * M) ≤ W → W ≤ rowSpace M →
      Module.finrank K W ≤ Module.finrank K (rowSpace (L0 * M)) + r →
      ∃ R : Matrix (Fin r) (Fin n) K,
        rowSpace (Matrix.fromRows L0 R * M) = W) :=
  ⟨fun R => by simpa using sandwich L0 R M,
   fun W hW0 hWT hdim => sandwich_converse L0 M W hW0 hWT hdim⟩

/-- [Corollary 1] 最少自由行数：`W` 可由恰有 `r` 行的 `R` 实现，当且仅当
`dim W ≤ dim W₀ + r`，即 `dim (W / W₀) ≤ r`。 -/
theorem exists_witness_iff_finrank_le {r0 r n : ℕ} {m : Type*} [Fintype m]
    (L0 : Matrix (Fin r0) (Fin n) K) (M : Matrix (Fin n) m K)
    (W : Submodule K (m → K))
    (hW0 : rowSpace (L0 * M) ≤ W) (hWT : W ≤ rowSpace M) :
    (∃ R : Matrix (Fin r) (Fin n) K, rowSpace (Matrix.fromRows L0 R * M) = W) ↔
      Module.finrank K W ≤ Module.finrank K (rowSpace (L0 * M)) + r := by
  classical
  constructor
  · rintro ⟨R, hR⟩
    have h := (sandwich L0 R M).2.2.1
    rw [hR] at h
    simpa using h
  · exact fun h => sandwich_converse L0 M W hW0 hWT h

end Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.Sandwich
