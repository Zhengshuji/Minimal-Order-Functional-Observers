import Architect
import Mathlib

/-!
# 压缩判据所需的线性代数对象

本模块只提供定义：矩阵束、两块压缩数据、行对矩阵以及核空间基矩阵；
还有原始的代数条件与谱条件。压缩判据的陈述见 `Statements.lean`。
-/

namespace Q1.LinearAlgebra.Compression

open Matrix

variable {K : Type*} [Field K]

/-- (5a) 原始形式：`rank [LA; L; CA; C] = rank [L; CA; C]`。 -/
def rawAlgebraic {p q n : Type*} [Fintype p] [Fintype q] [Fintype n]
    (C CA : Matrix p n K) (L LA : Matrix q n K) : Prop :=
  (Matrix.fromRows LA (Matrix.fromRows L (Matrix.fromRows CA C))).rank =
    (Matrix.fromRows L (Matrix.fromRows CA C)).rank

/-- (5b) 原始形式：对每个 `λ`，`rank [λL − LA; CA; C] = rank [L; CA; C]`。 -/
def rawSpectral {p q n : Type*} [Fintype p] [Fintype q] [Fintype n]
    (C CA : Matrix p n K) (L LA : Matrix q n K) : Prop :=
  ∀ lam : K,
    (Matrix.fromRows (lam • L - LA) (Matrix.fromRows CA C)).rank =
      (Matrix.fromRows L (Matrix.fromRows CA C)).rank

/-- (5a) 压缩形式：`rank [H_A; H] = rank H`。 -/
def compressedAlgebraic {q k : Type*} [Fintype q] [Fintype k]
    (H HA : Matrix q k K) : Prop :=
  (Matrix.fromRows HA H).rank = H.rank

/-- 矩阵束 `P(λ) = λH - H_A`。 -/
@[blueprint "def.pencil"
  (title := /-- 02.01.01 §3.3 矩阵束 -/)
  (statement := /-- 给定同阶矩阵 $H,H_A$ 与频率 $\lambda$，定义 $P(\lambda)=\lambda H-H_A$。 -/)
  (hasProof := false) (latexEnv := "definition")]
def pencil {q k : Type*} (H HA : Matrix q k K) (lam : K) : Matrix q k K :=
  lam • H - HA

/-- (5b) 压缩形式：对每个频率，`rank (λH − H_A) = rank H`。 -/
def compressedSpectral {q k : Type*} [Fintype q] [Fintype k]
    (H HA : Matrix q k K) : Prop :=
  ∀ lam : K, (pencil H HA lam).rank = H.rank

/-- 两块压缩数据；`omega` 记录 `rank H`。 -/
@[blueprint "def.CompressionData"
  (title := /-- 02.01.01 §3.3 压缩数据 -/)
  (statement := /-- 记录压缩块 $H,H_A$、$\omega=\operatorname{rank}H$ 以及该等式。 -/)
  (hasProof := false) (latexEnv := "definition")]
structure CompressionData (q k : Type*) [Fintype q] [Fintype k] where
  H : Matrix q k K
  HA : Matrix q k K
  omega : ℕ
  homega : omega = H.rank

/-- 由 `L, A, N` 取得压缩数据 `H = L N`、`H_A = L A N`。 -/
@[blueprint "def.compressionOf"
  (title := /-- 02.01.01 §3.3 压缩数据构造 -/)
  (statement := /-- 由 $L,A,N$ 取 $H=LN$、$H_A=LAN$、$\omega=\operatorname{rank}H$。 -/)
  (hasProof := false) (latexEnv := "definition")]
noncomputable def compressionOf {q n k : Type*} [Fintype q] [Fintype n] [Fintype k]
    (L : Matrix q n K) (A : Matrix n n K) (N : Matrix n k K) :
    CompressionData (K := K) q k where
  H := L * N
  HA := L * A * N
  omega := (L * N).rank
  homega := rfl

/-- 行对矩阵 `M_pair = [N, A N]`。 -/
@[blueprint "def.pairMatrix"
  (title := /-- 02.01.01 §3.8 行对矩阵 -/)
  (statement := /-- 定义 $M_{\mathrm{pair}}=[N,AN]$。 -/)
  (hasProof := false) (latexEnv := "definition")]
def pairMatrix {n k : Type*} [Fintype n] [Fintype k]
    (N : Matrix n k K) (A : Matrix n n K) : Matrix n (k ⊕ k) K :=
  Matrix.fromCols N (A * N)

/-- 核空间基矩阵：列张成 `ker P`。 -/
@[blueprint "def.kernelBasisMatrix"
  (title := /-- 02.01.01 §3.2 核空间 -/)
  (statement := /-- 对矩阵 $P$，该矩阵的列由 $\ker P$ 的一组基按坐标排成，列指标取该核的有限维数。 -/)
  (hasProof := false) (latexEnv := "definition")]
noncomputable def kernelBasisMatrix {m n : Type*} [Fintype m] [Fintype n]
    (P : Matrix m n K) :
    Matrix n (Fin (Module.finrank K (LinearMap.ker P.mulVecLin))) K := by
  classical
  let b := Module.finBasis K (LinearMap.ker P.mulVecLin)
  exact fun i j => (b j : n → K) i

end Q1.LinearAlgebra.Compression
