import Q1.Observer.Compression.Definitions
import Q1.Observer.Compression.Target.Definitions
import Q1.LinearAlgebra.Compression.Definitions
import Q1.LinearAlgebra.RowCore.Definitions

/-!
# 02.02.01 全列秩矩阵束压缩：独立陈述

给定第一压缩块的秩分解 `H = X B`（`X` 列满秩、`B` 行满秩），
把 `(5a)`、`(5b)` 改写为坐标块 `H_A = G B`、`Q(λ) = λX − G` 上的条件。
-/

namespace Q1.Observer.Compression

open Matrix
open Q1.LinearAlgebra.Compression
open Q1.LinearAlgebra.RowCore

/-- 02.02.01 §3.2：`(5a)` 的坐标形式。 -/
abbrev exists_factor_iff_exists_factor_mul_statement : Prop :=
  ∀ {K : Type*} [Field K] {q k ω : ℕ} (X : Matrix (Fin q) (Fin ω) K)
    (B : Matrix (Fin ω) (Fin k) K) (H HA : Matrix (Fin q) (Fin k) K) (hH : H = X * B)
    (XL : Matrix (Fin ω) (Fin q) K) (hXL : XL * X = 1),
    (∃ F : Matrix (Fin q) (Fin q) K, HA = F * H) ↔
      (∃ G : Matrix (Fin q) (Fin ω) K, HA = G * B)

/-- 02.02.01 §3.3：`P(λ) = Q(λ) B`，其中 `Q(λ) = λX − F X`。 -/
abbrev pencil_eq_mul_statement : Prop :=
  ∀ {K : Type*} [Field K] {q k ω : Type*} [Fintype q] [Fintype k] [Fintype ω]
    (X : Matrix q ω K) (B : Matrix ω k K) (F : Matrix q q K) (lam : K),
    lam • (X * B) - (F * X) * B = (lam • X - F * X) * B

/-- 02.02.01 §3.3：`Q(λ) = (λ I − F) X`。 -/
abbrev pencilQ_eq_statement : Prop :=
  ∀ {K : Type*} [Field K] {q ω : Type*} [Fintype q] [DecidableEq q] [Fintype ω]
    (X : Matrix q ω K) (F : Matrix q q K) (lam : K),
    lam • X - F * X = (lam • (1 : Matrix q q K) - F) * X

/-- 02.02.01 §3.3：`rank P(λ) = rank Q(λ)`。 -/
abbrev rank_pencil_eq_rank_pencilQ_statement : Prop :=
  ∀ {K : Type*} [Field K] {q k ω : ℕ}
    (X : Matrix (Fin q) (Fin ω) K) (B : Matrix (Fin ω) (Fin k) K)
    (F : Matrix (Fin q) (Fin q) K) (C : Matrix (Fin k) (Fin ω) K)
    (_h : B * C = 1) (lam : K),
    (lam • (X * B) - (F * X) * B).rank = (lam • X - F * X).rank

/-- 02.02.01 §3.4：`(5b)` 的坐标形式。 -/
abbrev spectral_iff_rank_pencilQ_statement : Prop :=
  ∀ {K : Type*} [Field K] {q k ω : ℕ} (X : Matrix (Fin q) (Fin ω) K)
    (B : Matrix (Fin ω) (Fin k) K) (F : Matrix (Fin q) (Fin q) K)
    (C : Matrix (Fin k) (Fin ω) K) (h : B * C = 1),
    (∀ lam : K, (lam • (X * B) - (F * X) * B).rank = ω) ↔
      (∀ lam : K, (lam • X - F * X).rank = ω)

/-- 02.02.01 §3.5：由 `(X,G,B)` 恢复 `(H,H_A)`。 -/
abbrev recover_compressed_from_reduced_statement : Prop :=
  ∀ {K : Type*} [Field K] {q : Type*} [Fintype q] [DecidableEq q] {k ω : ℕ}
    (X : Matrix q (Fin ω) K) (G : Matrix q (Fin ω) K)
    (B : Matrix (Fin ω) (Fin k) K)
    (XL : Matrix (Fin ω) q K) (hXL : XL * X = 1)
    (C : Matrix (Fin k) (Fin ω) K) (hBC : B * C = 1)
    (hQ : ∀ lam : K, (lam • X - G).rank = ω),
    compressedAlgebraic (X * B) (G * B) ∧ compressedSpectral (X * B) (G * B)

/-- 02.02.01 §3.7：满行秩因子选择的非唯一性。
取两个不同的满行秩因子，由同一约化数据恢复出的压缩对都可行，但第一压缩块不同。 -/
abbrev coordinate_nonunique_statement : Prop :=
  ∃ (X G : Matrix (Fin 2) (Fin 1) ℂ)
    (B₁ B₂ : Matrix (Fin 1) (Fin 1) ℂ)
    (XL : Matrix (Fin 1) (Fin 2) ℂ)
    (C₁ C₂ : Matrix (Fin 1) (Fin 1) ℂ),
    XL * X = 1 ∧ B₁ * C₁ = 1 ∧ B₂ * C₂ = 1 ∧
    (∀ lam : ℂ, (lam • X - G).rank = 1) ∧
    (compressedAlgebraic (X * B₁) (G * B₁) ∧ compressedSpectral (X * B₁) (G * B₁)) ∧
    (compressedAlgebraic (X * B₂) (G * B₂) ∧ compressedSpectral (X * B₂) (G * B₂)) ∧
    X * B₁ ≠ X * B₂

/-- 02.02.01 §3.6：由 `(X,G,B_H)` 与内逆恢复自由行块 `R`。 -/
abbrev recover_freeRows_from_reduced_statement : Prop :=
  ∀ {K : Type*} [Field K] {r0 r n k ω : ℕ}
    (X0 : Matrix (Fin r0) (Fin ω) K) (Xf : Matrix (Fin r) (Fin ω) K)
    (G0 : Matrix (Fin r0) (Fin ω) K) (Gf : Matrix (Fin r) (Fin ω) K)
    (B : Matrix (Fin ω) (Fin k) K)
    (L0 : Matrix (Fin r0) (Fin n) K)
    (A : Matrix (Fin n) (Fin n) K) (N : Matrix (Fin n) (Fin k) K)
    (XL : Matrix (Fin ω) (Fin r0 ⊕ Fin r) K)
    (hXL : XL * Matrix.fromRows X0 Xf = 1)
    (C : Matrix (Fin k) (Fin ω) K) (hBC : B * C = 1)
    (hQ : ∀ lam : K,
      (lam • Matrix.fromRows X0 Xf - Matrix.fromRows G0 Gf).rank = ω)
    (hX0 : X0 * B = L0 * N)
    (hG0 : G0 * B = L0 * A * N)
    (hpair : rowSpace (Matrix.fromCols (Xf * B) (Gf * B)) ≤ rowSpace (pairMatrix N A))
    (Md : Matrix (Fin k ⊕ Fin k) (Fin n) K)
    (hMd : pairMatrix N A * Md * pairMatrix N A = pairMatrix N A),
    let R := recoveredFreeRows Xf Gf B Md
    R * N = Xf * B ∧ R * A * N = Gf * B ∧
      (Matrix.fromRows L0 R) * N = Matrix.fromRows X0 Xf * B ∧
      (Matrix.fromRows L0 R) * A * N = Matrix.fromRows G0 Gf * B ∧
      compressedAlgebraic ((Matrix.fromRows L0 R) * N) ((Matrix.fromRows L0 R) * A * N) ∧
      compressedSpectral ((Matrix.fromRows L0 R) * N) ((Matrix.fromRows L0 R) * A * N)

/-- 02.02.02 §3.2：行空间落在目标空间 `S` 中。 -/
abbrev rows_eq_and_subset_targetSpace_statement : Prop :=
  ∀ {K : Type*} [Field K] {q n k : Type*}
    [Fintype q] [Fintype n] [Fintype k] [DecidableEq n]
    (L : Matrix q n K) (A : Matrix n n K) (N : Matrix n k K)
    (hA : compressedAlgebraic (L * N) (L * A * N))
    (hS : compressedSpectral (L * N) (L * A * N)),
    rowSpace (L * A * N) = rowSpace (L * N) ∧
      rowSpace (L * A * N) ≤ targetRowSpace N A

/-- 02.02.02 §3.3：目标空间中的坐标化。 -/
abbrev exists_target_coordinates_statement : Prop :=
  ∀ {K : Type*} [Field K] {q n k ℓ : ℕ}
    (L : Matrix (Fin q) (Fin n) K) (A : Matrix (Fin n) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K)
    (B_S : Matrix (Fin ℓ) (Fin k) K)
    (hBS : rowSpace B_S = targetRowSpace N A)
    (hA : compressedAlgebraic (L * N) (L * A * N))
    (hS : compressedSpectral (L * N) (L * A * N)),
    ∃ Hhat HAhat : Matrix (Fin q) (Fin ℓ) K,
      L * N = Hhat * B_S ∧ L * A * N = HAhat * B_S

/-- 02.02.02 §3.4：两种压缩的合并形式。 -/
abbrev combined_two_compressions_statement : Prop :=
  ∀ {K : Type*} [Field K] {q k ℓ : ℕ}
    (B_S : Matrix (Fin ℓ) (Fin k) K) (hBrank : B_S.rank = ℓ)
    (H HA : Matrix (Fin q) (Fin k) K)
    (Hhat HAhat : Matrix (Fin q) (Fin ℓ) K)
    (hH : H = Hhat * B_S) (hHA : HA = HAhat * B_S)
    (hA : compressedAlgebraic H HA) (hS : compressedSpectral H HA),
    ∃ (ω : ℕ) (Xhat Ghat : Matrix (Fin q) (Fin ω) K)
      (T : Matrix (Fin ω) (Fin ℓ) K),
      H.rank = ω ∧ Hhat.rank = ω ∧
        Xhat.rank = ω ∧ Ghat.rank = ω ∧ T.rank = ω ∧
        Hhat = Xhat * T ∧ HAhat = Ghat * T ∧
        H = Xhat * T * B_S ∧ HA = Ghat * T * B_S

/-- 02.02.02 §3.5：坐标化后的数据恢复原矩阵束。 -/
abbrev coordinate_recovery_statement : Prop :=
  ∀ {K : Type*} [Field K] {q k ℓ : ℕ}
    (H HA : Matrix (Fin q) (Fin k) K)
    (Hhat HAhat : Matrix (Fin q) (Fin ℓ) K)
    (B_S : Matrix (Fin ℓ) (Fin k) K)
    (hH : H = Hhat * B_S) (hHA : HA = HAhat * B_S) (lam : K),
    lam • H - HA = (lam • Hhat - HAhat) * B_S

/-- 02.02.02 §3.6：两种压缩后的恢复。 -/
abbrev combined_coordinate_recovery_statement : Prop :=
  ∀ {K : Type*} [Field K] {q k ℓ ω : ℕ}
    (Xhat Ghat : Matrix (Fin q) (Fin ω) K)
    (T : Matrix (Fin ω) (Fin ℓ) K)
    (B_S : Matrix (Fin ℓ) (Fin k) K) (lam : K),
    lam • (Xhat * T * B_S) - Ghat * T * B_S =
      (lam • Xhat - Ghat) * T * B_S

/-- 02.02.02 §3.7：坐标选择的非唯一性。
存在两个不同的行基与对应坐标矩阵，它们恢复出同一个矩阵。 -/
abbrev coordinate_basis_nonunique_statement : Prop :=
  ∃ (B₁ B₂ Hhat₁ Hhat₂ : Matrix (Fin 1) (Fin 1) ℂ),
    B₁.rank = 1 ∧ B₂.rank = 1 ∧ B₁ ≠ B₂ ∧
      Hhat₁.rank = 1 ∧ Hhat₂.rank = 1 ∧
      Hhat₁ * B₁ = Hhat₂ * B₂ ∧ Hhat₁ ≠ Hhat₂

end Q1.Observer.Compression
