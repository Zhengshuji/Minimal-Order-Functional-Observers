import Q1.Section02_EquivalentReformulation.Subsection02_MatrixCompression.R02_02_01_FullColumnRank.Definitions

/-! R02_02_01_FullColumnRank 的独立命题（初步迁移）。 -/

namespace Q1.Section02_EquivalentReformulation.Subsection02_MatrixCompression.FullColumnRank

open Matrix
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs
open Q1.Section02_EquivalentReformulation.Tools.GeneralizedInverse
/--
02.02.01.2 $(5a)$ 的坐标形式。

原声明注释：02.02.01.2：`H = X * B` 时，`(5a)` 的 `F`-形式与 `G`-形式等价。
这是 `Q1.Tools.LinearAlgebra.Subsection01_Compression.FullColumnRank` 对应声明的 Section 02 薄封装。

形式化约定：`exists_factor_iff_exists_factor_mul_statement` 与原定理共享完整类型，变量、实例与假设由 `∀` 显式绑定；该声明只表达本条目已形式化的版本。

覆盖范围：本轮为 Section 02 初步结构迁移；原条目的完整边界与语义复核见 [Section 02 迁移记录](../../../../lean/docs/Section02迁移记录.md)。
-/
abbrev exists_factor_iff_exists_factor_mul_statement : Prop :=
  ∀ {K : Type*} [Field K] {q k ω : ℕ} (X : Matrix (Fin q) (Fin ω) K)
    (B : Matrix (Fin ω) (Fin k) K) (H HA : Matrix (Fin q) (Fin k) K) (hH : H = X * B)
    (XL : Matrix (Fin ω) (Fin q) K) (hXL : XL * X = 1),
    (∃ F : Matrix (Fin q) (Fin q) K, HA = F * H) ↔
      (∃ G : Matrix (Fin q) (Fin ω) K, HA = G * B)

/--
02.02.01.3 压缩恒等式与秩的保持。

原声明注释：02.02.01.3：`P(λ) = Q(λ) * B`。

形式化约定：`pencil_eq_mul_statement` 与原定理共享完整类型，变量、实例与假设由 `∀` 显式绑定；该声明只表达本条目已形式化的版本。

覆盖范围：本轮为 Section 02 初步结构迁移；原条目的完整边界与语义复核见 [Section 02 迁移记录](../../../../lean/docs/Section02迁移记录.md)。
-/
abbrev pencil_eq_mul_statement : Prop :=
  ∀ {K : Type*} [Field K] {q k ω : Type*} [Fintype q] [Fintype k] [Fintype ω]
    (X : Matrix q ω K) (B : Matrix ω k K) (G : Matrix q ω K) (lam : K),
    lam • (X * B) - G * B = (lam • X - G) * B

/--
02.02.01.4 $(5b)$ 的坐标形式。

原声明注释：02.02.01.4：`(5b)` 对 `P` 与对 `Q` 等价。
这是 `Q1.Tools.LinearAlgebra.Subsection01_Compression.FullColumnRank` 对应声明的 Section 02 薄封装（`G = F * X`）。

形式化约定：`spectral_iff_rank_pencilQ_statement` 与原定理共享完整类型，变量、实例与假设由 `∀` 显式绑定；该声明只表达本条目已形式化的版本。

覆盖范围：本轮为 Section 02 初步结构迁移；原条目的完整边界与语义复核见 [Section 02 迁移记录](../../../../lean/docs/Section02迁移记录.md)。
-/
abbrev spectral_iff_rank_pencilQ_statement : Prop :=
  ∀ {K : Type*} [Field K] {q k ω : ℕ} (X : Matrix (Fin q) (Fin ω) K)
    (B : Matrix (Fin ω) (Fin k) K) (F : Matrix (Fin q) (Fin q) K)
    (C : Matrix (Fin k) (Fin ω) K) (h : B * C = 1),
    (∀ lam : K, (lam • (X * B) - (F * X) * B).rank = ω) ↔
      (∀ lam : K, (lam • X - F * X).rank = ω)

/--
02.02.01.5 由 $(X,G)$ 恢复 $H,H_A$。

原声明注释：02.02.01.5：若 `X` 列满秩（左逆 `XL`），`B` 行满秩（右逆 `C`），
且约化束 `Q(λ) = λX - G` 处处满列秩，则由 `(X, G, B)` 恢复的
`H = X * B`、`H_A = G * B` 满足 `(5a)` 与 `(5b)`。

形式化约定：`recover_compressed_from_reduced_statement` 与原定理共享完整类型，变量、实例与假设由 `∀` 显式绑定；该声明只表达本条目已形式化的版本。

覆盖范围：本轮为 Section 02 初步结构迁移；原条目的完整边界与语义复核见 [Section 02 迁移记录](../../../../lean/docs/Section02迁移记录.md)。
-/
abbrev recover_compressed_from_reduced_statement : Prop :=
  ∀ {K : Type*} [Field K] {q : Type*} [Fintype q] [DecidableEq q] {k ω : ℕ}
    (X : Matrix q (Fin ω) K) (G : Matrix q (Fin ω) K)
    (B : Matrix (Fin ω) (Fin k) K)
    (XL : Matrix (Fin ω) q K) (hXL : XL * X = 1)
    (C : Matrix (Fin k) (Fin ω) K) (hBC : B * C = 1)
    (hQ : ∀ lam : K, (lam • X - G).rank = ω),
    compressedAlgebraic (X * B) (G * B) ∧ compressedSpectral (X * B) (G * B)

/--
02.02.01.6 由 $(X,G,B_H)$ 恢复 $R$。

原声明注释：02.02.01.6：在约化条件 `(5a)(5b)` 与秩分解 `H = X B_H`、`H_A = G B_H` 下，
若 `X_0 B_H = L_0 N`、`G_0 B_H = L_0 A N`，且 `row [X_f B_H  G_f B_H] ⊆ row M_pair`，
则 `R = [X_f B_H  G_f B_H] M_pair^†` 对所有内逆 `M_pair^†` 恢复自由行，
且 `L = [L_0; R]` 的压缩数据为 `(H, H_A)` 并满足 `(5a)(5b)`。

形式化约定：`recover_freeRows_from_reduced_statement` 与原定理共享完整类型，变量、实例与假设由 `∀` 显式绑定；该声明只表达本条目已形式化的版本。

覆盖范围：本轮为 Section 02 初步结构迁移；原条目的完整边界与语义复核见 [Section 02 迁移记录](../../../../lean/docs/Section02迁移记录.md)。
-/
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
    (hpair : rowSpace (Matrix.fromCols (Xf * B) (Gf * B)) ≤ rowSpace (rowPairMatrix N A))
    (Md : Matrix (Fin k ⊕ Fin k) (Fin n) K)
    (hMd : rowPairMatrix N A * Md * rowPairMatrix N A = rowPairMatrix N A),
    let R := recoveredFreeRows Xf Gf B Md
    R * N = Xf * B ∧ R * A * N = Gf * B ∧
      (Matrix.fromRows L0 R) * N = Matrix.fromRows X0 Xf * B ∧
      (Matrix.fromRows L0 R) * A * N = Matrix.fromRows G0 Gf * B ∧
      compressedAlgebraic ((Matrix.fromRows L0 R) * N) ((Matrix.fromRows L0 R) * A * N) ∧
      compressedSpectral ((Matrix.fromRows L0 R) * N) ((Matrix.fromRows L0 R) * A * N)

end Q1.Section02_EquivalentReformulation.Subsection02_MatrixCompression.FullColumnRank
