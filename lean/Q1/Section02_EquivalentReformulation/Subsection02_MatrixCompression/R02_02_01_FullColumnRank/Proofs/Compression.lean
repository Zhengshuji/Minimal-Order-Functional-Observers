import Q1.Section02_EquivalentReformulation.Subsection02_MatrixCompression.R02_02_01_FullColumnRank.Statements
import Q1.Section02_EquivalentReformulation.Subsection02_MatrixCompression.R02_02_01_FullColumnRank.Internal.Auxiliary

/-! R02_02_01_FullColumnRank 的正文证明（Compression）。 -/

namespace Q1.Section02_EquivalentReformulation.Subsection02_MatrixCompression.FullColumnRank

open Matrix
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs
open Q1.Section02_EquivalentReformulation.Tools.GeneralizedInverse
variable {K : Type*} [Field K]

/-- 02.02.01.2：`H = X * B` 时，`(5a)` 的 `F`-形式与 `G`-形式等价。
这是 `Q1.Tools.LinearAlgebra.Subsection01_Compression.FullColumnRank` 对应声明的 Section 02 薄封装。 -/
theorem exists_factor_iff_exists_factor_mul {q k ω : ℕ} (X : Matrix (Fin q) (Fin ω) K)
    (B : Matrix (Fin ω) (Fin k) K) (H HA : Matrix (Fin q) (Fin k) K) (hH : H = X * B)
    (XL : Matrix (Fin ω) (Fin q) K) (hXL : XL * X = 1) :
    (∃ F : Matrix (Fin q) (Fin q) K, HA = F * H) ↔
      (∃ G : Matrix (Fin q) (Fin ω) K, HA = G * B) :=
  Q1.Tools.LinearAlgebra.Subsection01_Compression.FullColumnRank.exists_factor_iff_exists_factor_mul
    X B H HA hH XL hXL

/-! ## 02.02.01.3 压缩恒等式与秩的保持 -/

example : exists_factor_iff_exists_factor_mul_statement := @exists_factor_iff_exists_factor_mul

/-- 02.02.01.3：`P(λ) = Q(λ) * B`。 -/
theorem pencil_eq_mul {q k ω : Type*} [Fintype q] [Fintype k] [Fintype ω]
    (X : Matrix q ω K) (B : Matrix ω k K) (G : Matrix q ω K) (lam : K) :
    lam • (X * B) - G * B = (lam • X - G) * B := by
  simp [Matrix.sub_mul, Matrix.smul_mul]

example : pencil_eq_mul_statement := @pencil_eq_mul

/-- 02.02.01.4：`(5b)` 对 `P` 与对 `Q` 等价。
这是 `Q1.Tools.LinearAlgebra.Subsection01_Compression.FullColumnRank` 对应声明的 Section 02 薄封装（`G = F * X`）。 -/
theorem spectral_iff_rank_pencilQ {q k ω : ℕ} (X : Matrix (Fin q) (Fin ω) K)
    (B : Matrix (Fin ω) (Fin k) K) (F : Matrix (Fin q) (Fin q) K)
    (C : Matrix (Fin k) (Fin ω) K) (h : B * C = 1) :
    (∀ lam : K, (lam • (X * B) - (F * X) * B).rank = ω) ↔
      (∀ lam : K, (lam • X - F * X).rank = ω) :=
  Q1.Tools.LinearAlgebra.Subsection01_Compression.FullColumnRank.spectral_iff_rank_pencilQ
    X B F C h

example : spectral_iff_rank_pencilQ_statement := @spectral_iff_rank_pencilQ

/-- 02.02.01.5：若 `X` 列满秩（左逆 `XL`），`B` 行满秩（右逆 `C`），
且约化束 `Q(λ) = λX - G` 处处满列秩，则由 `(X, G, B)` 恢复的
`H = X * B`、`H_A = G * B` 满足 `(5a)` 与 `(5b)`。 -/
theorem recover_compressed_from_reduced {q : Type*} [Fintype q] [DecidableEq q] {k ω : ℕ}
    (X : Matrix q (Fin ω) K) (G : Matrix q (Fin ω) K)
    (B : Matrix (Fin ω) (Fin k) K)
    (XL : Matrix (Fin ω) q K) (hXL : XL * X = 1)
    (C : Matrix (Fin k) (Fin ω) K) (hBC : B * C = 1)
    (hQ : ∀ lam : K, (lam • X - G).rank = ω) :
    compressedAlgebraic (X * B) (G * B) ∧ compressedSpectral (X * B) (G * B) := by
  constructor
  · rw [compressedAlgebraic_iff_rowSpace]
    have hfactor : G * B = (G * XL) * (X * B) := by
      rw [← Matrix.mul_assoc (G * XL) X B, Matrix.mul_assoc G XL X, hXL, Matrix.mul_one]
    rw [hfactor]
    exact rowSpace_mul_le (G * XL) (X * B)
  · intro lam
    have hHrank : (X * B).rank = ω := by
      rw [rank_mul_eq_of_mul_eq_one X B C hBC, rank_eq_of_left_inverse X XL hXL]
    have hP : lam • (X * B) - G * B = (lam • X - G) * B := pencil_eq_mul X B G lam
    rw [hP, rank_mul_eq_of_mul_eq_one (lam • X - G) B C hBC, hQ lam]
    exact hHrank.symm

/-! ## 02.02.01.6 由 `(X, G, B_H)` 恢复自由行 `R` -/

example : recover_compressed_from_reduced_statement := @recover_compressed_from_reduced

/-- 02.02.01.6：在约化条件 `(5a)(5b)` 与秩分解 `H = X B_H`、`H_A = G B_H` 下，
若 `X_0 B_H = L_0 N`、`G_0 B_H = L_0 A N`，且 `row [X_f B_H  G_f B_H] ⊆ row M_pair`，
则 `R = [X_f B_H  G_f B_H] M_pair^†` 对所有内逆 `M_pair^†` 恢复自由行，
且 `L = [L_0; R]` 的压缩数据为 `(H, H_A)` 并满足 `(5a)(5b)`。 -/
theorem recover_freeRows_from_reduced {r0 r n k ω : ℕ}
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
    (hMd : rowPairMatrix N A * Md * rowPairMatrix N A = rowPairMatrix N A) :
    let R := recoveredFreeRows Xf Gf B Md
    R * N = Xf * B ∧ R * A * N = Gf * B ∧
      (Matrix.fromRows L0 R) * N = Matrix.fromRows X0 Xf * B ∧
      (Matrix.fromRows L0 R) * A * N = Matrix.fromRows G0 Gf * B ∧
      compressedAlgebraic ((Matrix.fromRows L0 R) * N) ((Matrix.fromRows L0 R) * A * N) ∧
      compressedSpectral ((Matrix.fromRows L0 R) * N) ((Matrix.fromRows L0 R) * A * N) := by
  classical
  let Z : Matrix (Fin r) (Fin k ⊕ Fin k) K := Matrix.fromCols (Xf * B) (Gf * B)
  have hZ : ∀ i, Z i ∈ rowSpace (rowPairMatrix N A) := fun i =>
    hpair (Submodule.subset_span ⟨i, rfl⟩)
  have hlift : (Z * Md) * rowPairMatrix N A = Z :=
    matrix_lift_with_generalized_inverse (rowPairMatrix N A) Md Z hMd hZ
  let R : Matrix (Fin r) (Fin n) K := Z * Md
  have hrow : rowPairMatrix N A = Matrix.fromCols N (A * N) := rowPairMatrix_eq_fromCols N A
  have hlift' : Matrix.fromCols (R * N) (R * (A * N)) =
      Matrix.fromCols (Xf * B) (Gf * B) := by
    have h := hlift
    rw [hrow, show Z * Md = R from rfl, Matrix.mul_fromCols] at h
    simpa [Z] using h
  have hRN : R * N = Xf * B := by
    have h := congrArg Matrix.toCols₁ hlift'
    simpa using h
  have hRAN : R * (A * N) = Gf * B := by
    have h := congrArg Matrix.toCols₂ hlift'
    simpa using h
  have hRAN' : R * A * N = Gf * B := by
    rw [Matrix.mul_assoc, hRAN]
  have hL_N : (Matrix.fromRows L0 R) * N = Matrix.fromRows X0 Xf * B := by
    rw [Matrix.fromRows_mul, hRN, Matrix.fromRows_mul, hX0]
  have hL_AN : (Matrix.fromRows L0 R) * A * N = Matrix.fromRows G0 Gf * B := by
    rw [Matrix.mul_assoc]
    have hG0' : L0 * (A * N) = G0 * B := by
      rw [← Matrix.mul_assoc L0 A N]
      exact hG0.symm
    rw [Matrix.fromRows_mul, hG0', hRAN, Matrix.fromRows_mul]
  have hfeas :
      compressedAlgebraic (Matrix.fromRows X0 Xf * B) (Matrix.fromRows G0 Gf * B) ∧
        compressedSpectral (Matrix.fromRows X0 Xf * B) (Matrix.fromRows G0 Gf * B) :=
    recover_compressed_from_reduced (Matrix.fromRows X0 Xf) (Matrix.fromRows G0 Gf)
      B XL hXL C hBC hQ
  have hcompA :
      compressedAlgebraic ((Matrix.fromRows L0 R) * N) ((Matrix.fromRows L0 R) * A * N) := by
    rw [hL_N, hL_AN]
    exact hfeas.1
  have hcompS :
      compressedSpectral ((Matrix.fromRows L0 R) * N) ((Matrix.fromRows L0 R) * A * N) := by
    rw [hL_N, hL_AN]
    exact hfeas.2
  exact ⟨by simpa [recoveredFreeRows, R, Z] using hRN,
    by simpa [recoveredFreeRows, R, Z] using hRAN',
    by simpa [recoveredFreeRows, R, Z] using hL_N,
    by simpa [recoveredFreeRows, R, Z] using hL_AN,
    by simpa [recoveredFreeRows, R, Z] using hcompA,
    by simpa [recoveredFreeRows, R, Z] using hcompS⟩

example : recover_freeRows_from_reduced_statement := @recover_freeRows_from_reduced

end Q1.Section02_EquivalentReformulation.Subsection02_MatrixCompression.FullColumnRank
