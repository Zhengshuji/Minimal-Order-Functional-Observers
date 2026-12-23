import Mathlib

/-!
# 压缩判据所需的线性代数对象

本模块只提供定义：矩阵束、两块压缩数据、行对矩阵以及核空间基矩阵。
压缩判据的陈述见 `Statements.lean`。
-/

namespace Q1.LinearAlgebra.Compression

open Matrix

variable {K : Type*} [Field K]

/-- 矩阵束 `P(λ) = λH - H_A`。 -/
def pencil {q k : Type*} (H HA : Matrix q k K) (lam : K) : Matrix q k K :=
  lam • H - HA

/-- 两块压缩数据；`omega` 记录 `rank H`。 -/
structure CompressionData (q k : Type*) [Fintype q] [Fintype k] where
  H : Matrix q k K
  HA : Matrix q k K
  omega : ℕ
  homega : omega = H.rank

/-- 由 `L, A, N` 取得压缩数据 `H = L N`、`H_A = L A N`。 -/
noncomputable def compressionOf {q n k : Type*} [Fintype q] [Fintype n] [Fintype k]
    (L : Matrix q n K) (A : Matrix n n K) (N : Matrix n k K) :
    CompressionData (K := K) q k where
  H := L * N
  HA := L * A * N
  omega := (L * N).rank
  homega := rfl

/-- 行对矩阵 `M_pair = [N, A N]`。 -/
def pairMatrix {n k : Type*} [Fintype n] [Fintype k]
    (N : Matrix n k K) (A : Matrix n n K) : Matrix n (k ⊕ k) K :=
  Matrix.fromCols N (A * N)

/-- 核空间基矩阵：列张成 `ker P`。 -/
noncomputable def kernelBasisMatrix {m n : Type*} [Fintype m] [Fintype n]
    (P : Matrix m n K) :
    Matrix n (Fin (Module.finrank K (LinearMap.ker P.mulVecLin))) K := by
  classical
  let b := Module.finBasis K (LinearMap.ker P.mulVecLin)
  exact fun i j => (b j : n → K) i

end Q1.LinearAlgebra.Compression
