import Q1.LinearAlgebra.Compression.Definitions
import Q1.LinearAlgebra.RowCore.Definitions

/-!
# 02.01.01 压缩判据的独立陈述

一般域秩恒等式与复域压缩判据的命题层。压缩数据按正文取在复域上；
行堆叠采用 `[CA; C]` 的顺序，它与 `[C; CA]` 只相差行置换，核与秩相同。
-/

namespace Q1.LinearAlgebra.Compression

open Matrix
open Q1.LinearAlgebra.RowCore

/--
02.01.01 §3.1 一般域秩恒等式。
`N` 的列张成 `ker P`；不要求 `N` 的列指标最少或列线性无关。
-/
abbrev rank_fromRows_eq_rank_add_rank_mul_statement : Prop :=
  ∀ {K : Type*} [Field K] {m n p r : Type*}
    [Fintype m] [Fintype n] [Fintype p] [Fintype r]
    (P : Matrix m n K) (M : Matrix p n K) (N : Matrix n r K)
    (_hN : N.mulVecLin.range = P.mulVecLin.ker),
    (Matrix.fromRows P M).rank = P.rank + (M * N).rank

/--
02.01.01 §3.4 `(5a)` 的行空间形式。
`C, CA, L, LA` 为复矩阵，`N` 的列张成 `ker [CA; C]`；不额外假设 `N` 的列满秩。
-/
abbrev rawAlgebraic_iff_rowSpace_statement : Prop :=
  ∀ {p q n k : Type*} [Fintype p] [Fintype q] [Fintype n] [Fintype k]
    (C CA : Matrix p n ℂ) (L LA : Matrix q n ℂ) (N : Matrix n k ℂ)
    (_hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker),
    rawAlgebraic C CA L LA ↔ rowSpace (LA * N) ≤ rowSpace (L * N)

/--
02.01.01 §3.5 `(5a)` 与同一方阵因子化形式的等价。
因子化矩阵 `F` 与 `H` 同阶，`LA * N = F * (L * N)`。
-/
abbrev rawAlgebraic_iff_exists_factor_statement : Prop :=
  ∀ {p q n k : Type*} [Fintype p] [Fintype q] [Fintype n] [Fintype k] [DecidableEq q]
    (C CA : Matrix p n ℂ) (L LA : Matrix q n ℂ) (N : Matrix n k ℂ)
    (_hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker),
    rawAlgebraic C CA L LA ↔ ∃ F : Matrix q q ℂ, LA * N = F * (L * N)

/--
02.01.01 §3.6 `(5b)` 的逐点秩形式。
对全部复频率 `λ`，`rank P(λ) = rank H`；不额外假设代数条件。
-/
abbrev rawSpectral_iff_pointwiseRank_statement : Prop :=
  ∀ {p q n k : Type*} [Fintype p] [Fintype q] [Fintype n] [Fintype k]
    (C CA : Matrix p n ℂ) (L LA : Matrix q n ℂ) (N : Matrix n k ℂ)
    (_hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker),
    rawSpectral C CA L LA ↔
      ∀ lam : ℂ, (pencil (L * N) (LA * N) lam).rank = (L * N).rank

/--
02.01.01 §3.7 `(5b)` 推出压缩块秩相等。
-/
abbrev rank_HA_eq_rank_H_of_rawSpectral_statement : Prop :=
  ∀ {p q n k : Type*} [Fintype p] [Fintype q] [Fintype n] [Fintype k]
    (C CA : Matrix p n ℂ) (L LA : Matrix q n ℂ) (N : Matrix n k ℂ)
    (_hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker)
    (_h : rawSpectral C CA L LA),
    (LA * N).rank = (L * N).rank

/--
02.01.01 §3.9 固定行相容时的提升条件。
前 `r0` 行已由 `L0` 固定；`Hf, HAf` 是自由行块。等价条件为
`row [Hf HAf] ⊆ row [N AN]`，允许自由行数为零。
-/
abbrev lift_iff_rowSpace_pair_statement : Prop :=
  ∀ {r0 r n k : ℕ}
    (L0 : Matrix (Fin r0) (Fin n) ℂ) (N : Matrix (Fin n) (Fin k) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) (Hf HAf : Matrix (Fin r) (Fin k) ℂ),
    (∃ R : Matrix (Fin r) (Fin n) ℂ,
        (Matrix.fromRows L0 R) * N = Matrix.fromRows (L0 * N) Hf ∧
          (Matrix.fromRows L0 R) * A * N = Matrix.fromRows (L0 * A * N) HAf) ↔
      rowSpace (Matrix.fromCols Hf HAf) ≤ rowSpace (pairMatrix N A)

/--
02.01.01 §3.10 提升的非唯一性。
存在一组矩阵 `B, Y` 与两个不同的内逆，使行空间包含成立、两组恢复公式都成立，
但恢复出的矩阵不同。
-/
abbrev lift_nonunique_statement : Prop :=
  ∃ (B G₁ G₂ : Matrix (Fin 2) (Fin 2) ℂ) (Y : Matrix (Fin 1) (Fin 2) ℂ),
    B * G₁ * B = B ∧ B * G₂ * B = B ∧
      rowSpace Y ≤ rowSpace B ∧
      (Y * G₁) * B = Y ∧ (Y * G₂) * B = Y ∧ Y * G₁ ≠ Y * G₂

/--
02.01.01 §3.9 内逆恢复公式。
若 `G` 是 `B` 的内逆（`B G B = B`），且 `Y` 的行落在 `B` 的行空间中，
则 `(Y G) B = Y`。本陈述不主张内逆的存在性。
-/
abbrev generalizedInverse_lift_statement : Prop :=
  ∀ {K : Type*} [Field K] {n m r : Type*}
    [Fintype n] [Fintype m] [Fintype r]
    (B : Matrix n m K) (G : Matrix m n K) (Y : Matrix r m K),
    B * G * B = B →
      rowSpace Y ≤ rowSpace B →
        (Y * G) * B = Y

end Q1.LinearAlgebra.Compression
