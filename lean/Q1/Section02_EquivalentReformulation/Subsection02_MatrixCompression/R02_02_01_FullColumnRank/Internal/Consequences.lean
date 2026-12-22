import Q1.Section02_EquivalentReformulation.Subsection02_MatrixCompression.R02_02_01_FullColumnRank.Statements
import Q1.Section02_EquivalentReformulation.Subsection02_MatrixCompression.R02_02_01_FullColumnRank.Internal.Auxiliary
import Q1.Section02_EquivalentReformulation.Subsection02_MatrixCompression.R02_02_01_FullColumnRank.Proofs.Compression

/-! R02_02_01_FullColumnRank 的依赖正文目标的辅助引理。 -/

namespace Q1.Section02_EquivalentReformulation.Subsection02_MatrixCompression.FullColumnRank

open Matrix
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs
open Q1.Section02_EquivalentReformulation.Tools.GeneralizedInverse
variable {K : Type*} [Field K]

/-- 02.02.01.3：`rank P(λ) = rank Q(λ)`。 -/
theorem rank_pencil_eq_rank_pencilQ {q k : Type*} [Fintype q] [Fintype k] {ω : ℕ}
    (X : Matrix q (Fin ω) K) (B : Matrix (Fin ω) k K) (G : Matrix q (Fin ω) K)
    (C : Matrix k (Fin ω) K) (hBC : B * C = 1) (lam : K) :
    (lam • (X * B) - G * B).rank = (lam • X - G).rank := by
  rw [pencil_eq_mul X B G lam]
  exact rank_mul_eq_of_mul_eq_one (lam • X - G) B C hBC

/-! ## 02.02.01.4 `(5b)` 的坐标形式 -/

/-- 02.02.01.4：`G`-形式，允许任意满足 `H_A = G * B` 的 `G`。 -/
theorem spectral_iff_rank_pencilQ_of_mul {q k : Type*} [Fintype q] [Fintype k] {ω : ℕ}
    (X : Matrix q (Fin ω) K) (B : Matrix (Fin ω) k K) (G : Matrix q (Fin ω) K)
    (C : Matrix k (Fin ω) K) (hBC : B * C = 1) :
    (∀ lam : K, (lam • (X * B) - G * B).rank = ω) ↔
      (∀ lam : K, (lam • X - G).rank = ω) := by
  refine forall_congr' fun lam => ?_
  rw [pencil_eq_mul, rank_mul_eq_of_mul_eq_one (lam • X - G) B C hBC]

/-! ## 02.02.01.5 由 `(X, G)` 恢复 `H, H_A` -/

end Q1.Section02_EquivalentReformulation.Subsection02_MatrixCompression.FullColumnRank
