import Mathlib

/-!
`Q1/Section00_EquivalentReformulation/Subsection01_Compression/R00_01_02_CompressionCriterion/Definitions.lean`

00.01.02 的定义层：(5a)/(5b) 的原始形式与压缩形式、压缩块、以及矩阵束常秩的三种说法。
只含定义，不含证明。
-/

namespace Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion

open Matrix

variable {K : Type*} [Field K]

/-- [Definition] (5a) 原始形式：`rank [LA; L; CA; C] = rank [L; CA; C]`。 -/
def rawAlgebraic {p q n : Type*} [Fintype p] [Fintype q] [Fintype n]
    (C CA : Matrix p n K) (L LA : Matrix q n K) : Prop :=
  (Matrix.fromRows LA (Matrix.fromRows L (Matrix.fromRows CA C))).rank =
    (Matrix.fromRows L (Matrix.fromRows CA C)).rank

/-- [Definition] (5b) 原始形式：对每个 `λ`，`rank [λL − LA; CA; C] = rank [L; CA; C]`。 -/
def rawSpectral {p q n : Type*} [Fintype p] [Fintype q] [Fintype n]
    (C CA : Matrix p n K) (L LA : Matrix q n K) : Prop :=
  ∀ lam : K,
    (Matrix.fromRows (lam • L - LA) (Matrix.fromRows CA C)).rank =
      (Matrix.fromRows L (Matrix.fromRows CA C)).rank

/-- [Definition] (5a) 压缩形式：`rank [H_A; H] = rank H`。 -/
def compressedAlgebraic {q k : Type*} [Fintype q] [Fintype k]
    (H HA : Matrix q k K) : Prop :=
  (Matrix.fromRows HA H).rank = H.rank

/-- [Definition] (5b) 压缩形式（也用作论文的谱条件）：对每个 `λ`，`rank (λH − H_A) = rank H`。 -/
def SpectralCondition {q k : Type*} [Fintype q] [Fintype k]
    (H HA : Matrix q k K) : Prop :=
  ∀ lam : K, (lam • H - HA).rank = H.rank

/-- [Definition] 压缩块 `H = L N`。 -/
def compressedH {q n k : Type*} [Fintype q] [Fintype n] [Fintype k]
    (L : Matrix q n K) (N : Matrix n k K) : Matrix q k K :=
  L * N

/-- [Definition] 压缩块 `H_A = L A N`。 -/
def compressedHA {q n k : Type*} [Fintype q] [Fintype n] [Fintype k]
    (L : Matrix q n K) (A : Matrix n n K) (N : Matrix n k K) : Matrix q k K :=
  L * A * N

/-- [Definition] 矩阵束 `z • H − H_A` 的秩与 `z` 无关。 -/
def HasConstantRank {q k : Type*} [Fintype q] [Fintype k]
    (H HA : Matrix q k K) : Prop :=
  ∃ r : ℕ, ∀ z : K, (z • H - HA).rank = r

/-- [Definition] 逐点形式：任意两个 `z` 处秩相同。 -/
def RankIndependentOfScalar {q k : Type*} [Fintype q] [Fintype k]
    (H HA : Matrix q k K) : Prop :=
  ∀ z w : K, (z • H - HA).rank = (w • H - HA).rank

/-- [Definition] `compressedSpectral` 与 `SpectralCondition` 同义；保留旧名以免破坏已有引用。 -/
abbrev compressedSpectral {q k : Type*} [Fintype q] [Fintype k]
    (H HA : Matrix q k K) : Prop :=
  SpectralCondition H HA

end Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion
