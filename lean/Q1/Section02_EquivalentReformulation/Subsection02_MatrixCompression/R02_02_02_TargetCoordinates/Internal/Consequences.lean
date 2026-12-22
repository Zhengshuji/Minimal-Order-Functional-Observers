import Q1.Section02_EquivalentReformulation.Subsection02_MatrixCompression.R02_02_02_TargetCoordinates.Statements
import Q1.Section02_EquivalentReformulation.Subsection02_MatrixCompression.R02_02_02_TargetCoordinates.Internal.Auxiliary
import Q1.Section02_EquivalentReformulation.Subsection02_MatrixCompression.R02_02_02_TargetCoordinates.Proofs.Coordinates

/-! R02_02_02_TargetCoordinates 的依赖正文目标的辅助引理。 -/

namespace Q1.Section02_EquivalentReformulation.Subsection02_MatrixCompression.TargetCoordinates

open Matrix
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs
open Q1.Tools.LinearAlgebra.Subsection03_Projections.StructureBound
open Q1.Section02_EquivalentReformulation.Tools.GeneralizedInverse
open Q1.Section02_EquivalentReformulation.Subsection02_MatrixCompression.FullColumnRank
variable {K : Type*} [Field K]

/-- 02.02.02.4（原始数据形式）：在 `(5a)(5b)` 与行基 `B_S` 下，
同时得到目标坐标 `(Ĥ, Ĥ_A)` 与合并压缩 `H = X̂ T B_S`、`H_A = Ĝ T B_S`。 -/
theorem combined_two_compressions_of_feasible {q n k ℓ : ℕ}
    (L : Matrix (Fin q) (Fin n) K) (A : Matrix (Fin n) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K)
    (B_S : Matrix (Fin ℓ) (Fin k) K) (hBrank : B_S.rank = ℓ)
    (hBS : rowSpace B_S = targetRowSpace N A)
    (hA : compressedAlgebraic (L * N) (L * A * N))
    (hS : compressedSpectral (L * N) (L * A * N)) :
    ∃ (Hhat HAhat : Matrix (Fin q) (Fin ℓ) K) (ω : ℕ)
      (Xhat Ghat : Matrix (Fin q) (Fin ω) K)
      (T : Matrix (Fin ω) (Fin ℓ) K),
      L * N = Hhat * B_S ∧ L * A * N = HAhat * B_S ∧
        (L * N).rank = ω ∧ Hhat.rank = ω ∧
        Xhat.rank = ω ∧ Ghat.rank = ω ∧ T.rank = ω ∧
        Hhat = Xhat * T ∧ HAhat = Ghat * T ∧
        L * N = Xhat * T * B_S ∧ L * A * N = Ghat * T * B_S := by
  obtain ⟨Hhat, HAhat, hH, hHA⟩ := exists_target_coordinates L A N B_S hBS hA hS
  obtain ⟨ω, Xhat, Ghat, T, hHω, hHhatω, hX, hG, hT, hXT, hGT, hHout, hHAout⟩ :=
    combined_two_compressions B_S hBrank (L * N) (L * A * N) Hhat HAhat hH hHA hA hS
  exact ⟨Hhat, HAhat, ω, Xhat, Ghat, T, hH, hHA, hHω, hHhatω, hX, hG, hT,
    hXT, hGT, hHout, hHAout⟩

/-! ## 02.02.02.5 坐标恢复 -/

end Q1.Section02_EquivalentReformulation.Subsection02_MatrixCompression.TargetCoordinates
