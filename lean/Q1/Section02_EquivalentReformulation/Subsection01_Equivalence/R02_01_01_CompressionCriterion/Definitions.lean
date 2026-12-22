import Q1.Tools.LinearAlgebra.Subsection01_Compression.RankIdentity.Main
import Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion.Main
import Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs.Main
import Q1.Tools.LinearAlgebra.RowSpace
import Q1.Section02_EquivalentReformulation.Tools.GeneralizedInverse

/-! R02_01_01_CompressionCriterion 的定义层。 -/

namespace Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.CompressionCriterion

open Matrix
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Section02_EquivalentReformulation.Tools.GeneralizedInverse
variable {K : Type*} [Field K]

/-- 02.01.01.8：行对矩阵 `M_pair`。列指标采用等价的 `k ⊕ k` 表示。 -/
abbrev pairMatrix {n k : Type*} [Fintype n] [Fintype k]
    (N : Matrix n k K) (A : Matrix n n K) : Matrix n (k ⊕ k) K :=
  Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs.rowPairMatrix N A

/-- 02.01.01.3：压缩数据与矩阵束。 -/
structure CompressionData (q k : Type*) [Fintype q] [Fintype k] where
  H : Matrix q k K
  HA : Matrix q k K
  omega : ℕ
  homega : omega = H.rank

/-- 02.01.01.3：矩阵束 `P(λ) = λH - H_A`。 -/
def CompressionData.pencil {q k : Type*} [Fintype q] [Fintype k]
    (D : CompressionData (K := K) q k) (lam : K) : Matrix q k K :=
  lam • D.H - D.HA

/-- 02.01.01.3：由 `L,N,A` 取压缩数据；`ω = rank H`。 -/
noncomputable def compressionDataOf {q n k : Type*} [Fintype q] [Fintype n] [Fintype k]
    (L : Matrix q n K) (N : Matrix n k K) (A : Matrix n n K) :
    CompressionData (K := K) q k where
  H := L * N
  HA := L * A * N
  omega := (L * N).rank
  homega := rfl

/-- 02.01.01.2：核空间基矩阵 `N` 的构造。 -/
noncomputable def kernelBasisN {p n : ℕ} (C : Matrix (Fin p) (Fin n) K)
    (A : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n)
      (Fin (Module.finrank K
        (LinearMap.ker (Matrix.fromRows (C * A) C).mulVecLin))) K := by
  classical
  let T := Matrix.fromRows (C * A) C
  let b := Module.finBasis K (LinearMap.ker T.mulVecLin)
  exact fun i j => (b j : Fin n → K) i

/-- 02.01.01.9：由块行 `[H_f  H_{A,f}]` 与内逆恢复自由行。 -/
def liftFreeRows {r n k : ℕ}
    (Hf HAf : Matrix (Fin r) (Fin k) K)
    (Md : Matrix (Fin k ⊕ Fin k) (Fin n) K) : Matrix (Fin r) (Fin n) K :=
  Matrix.fromCols Hf HAf * Md

end Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.CompressionCriterion
