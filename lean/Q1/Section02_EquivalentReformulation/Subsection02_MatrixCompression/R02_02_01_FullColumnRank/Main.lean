import Q1.Section00_EquivalentReformulation.Subsection01_Compression.R00_01_02_CompressionCriterion.Main
import Q1.Section00_EquivalentReformulation.Subsection01_Compression.R00_01_03_FullColumnRank.Main
import Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.R00_02_01_AttainablePairs.Main
import Q1.Section02_EquivalentReformulation.Tools.GeneralizedInverse
import Q1.Section02_EquivalentReformulation.Tools.PivotFactorization
import Q1.Tools.RowSpace

/-!
# 02.02.01 全列秩矩阵束压缩

Section 02 接口：把压缩矩阵束 `P(λ) = λ H - H_A` 经秩分解 `H = X B_H` 写成
`P(λ) = Q(λ) B_H`，其中 `Q(λ) = λ X - G`、`G = F X`、`H_A = G B_H`。

本文件覆盖 02.02.01 的 §5 条目：

* `FullColumnRankReduction` / `exists_fullColumnRankReduction`（02.02.01.1）；
* `exists_factor_iff_exists_factor_mul`（02.02.01.2，薄封装旧 R00.01.03）；
* `pencil_eq_mul`、`pencilQ_eq`、`rank_mul_eq_of_mul_eq_one`（02.02.01.3）；
* `spectral_iff_rank_pencilQ`（02.02.01.4，薄封装旧 R00.01.03）；
* `recover_compressed_from_reduced`（02.02.01.5）；
* `recoveredFreeRows` / `recover_freeRows_from_reduced`（02.02.01.6）。

额外的存在性结论 `exists_left_inverse_of_rank_eq` 与 `exists_right_inverse_of_rank_eq`
补齐列满秩矩阵的左逆与行满秩矩阵的右逆。秩分解存在性复用
`PivotFactorization.exists_pivot_factorization`，再取左右逆。
-/

namespace Q1.Section02_EquivalentReformulation.Subsection02_MatrixCompression.FullColumnRank

open Matrix
open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion
open Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.AttainablePairs
open Q1.Section02_EquivalentReformulation.Tools.GeneralizedInverse

variable {K : Type*} [Field K]

/-! ## 02.02.01.1 秩分解与左右逆 -/

/-- 02.02.01.1：全列秩约化数据。`H = X * B`，`X` 列满秩（左逆 `XL`），
`B` 行满秩（右逆 `C`）。 -/
structure FullColumnRankReduction (K : Type*) [Field K] {q k : ℕ}
    (H : Matrix (Fin q) (Fin k) K) where
  omega : ℕ
  X : Matrix (Fin q) (Fin omega) K
  B : Matrix (Fin omega) (Fin k) K
  hH : H = X * B
  XL : Matrix (Fin omega) (Fin q) K
  hXL : XL * X = 1
  C : Matrix (Fin k) (Fin omega) K
  hBC : B * C = 1

/-- 有左逆的矩阵秩等于其列数。 -/
theorem rank_eq_of_left_inverse {m : Type*} [Fintype m] {ω : ℕ}
    (X : Matrix m (Fin ω) K) (XL : Matrix (Fin ω) m K) (hXL : XL * X = 1) :
    X.rank = ω := by
  have h1 : (XL * X).rank = ω := by
    rw [hXL]
    simp
  have h2 : (XL * X).rank ≤ X.rank := Matrix.rank_mul_le_right XL X
  have h3 : X.rank ≤ ω := by
    have h := Matrix.rank_le_card_width X
    simpa using h
  omega

/-- 列满秩（`rank X = ω`）的 `m × ω` 矩阵有左逆。 -/
theorem exists_left_inverse_of_rank_eq {m : Type*} [Fintype m] [DecidableEq m] {ω : ℕ}
    (X : Matrix m (Fin ω) K) (h : X.rank = ω) :
    ∃ XL : Matrix (Fin ω) m K, XL * X = 1 := by
  have hker : Module.finrank K ↥(LinearMap.ker X.mulVecLin) = 0 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (f := X.mulVecLin)
    have hran : Module.finrank K ↥(LinearMap.range X.mulVecLin) = ω := by
      rw [← Matrix.rank]
      exact h
    have hdom : Module.finrank K (Fin ω → K) = ω := by simp
    rw [hran, hdom] at hrn
    omega
  have hbot : LinearMap.ker X.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hker
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective X.mulVecLin hbot
  refine ⟨(Matrix.toLin').symm g, ?_⟩
  have hto : Matrix.toLin' ((Matrix.toLin').symm g) = g := LinearEquiv.apply_symm_apply _ _
  have hXL : ((Matrix.toLin').symm g : Matrix (Fin ω) m K).mulVecLin = g := hto
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_apply', Matrix.toLin'_apply', Matrix.mulVecLin_mul,
    Matrix.mulVecLin_one, hXL]
  exact hg

/-- 行满秩（`rank B = ω`）的 `ω × m` 矩阵有右逆。 -/
theorem exists_right_inverse_of_rank_eq {m : Type*} [Fintype m] [DecidableEq m] {ω : ℕ}
    (B : Matrix (Fin ω) m K) (h : B.rank = ω) :
    ∃ C : Matrix m (Fin ω) K, B * C = 1 := by
  have hT : B.transpose.rank = ω := by
    simpa [Matrix.rank_transpose] using h
  obtain ⟨L, hL⟩ := exists_left_inverse_of_rank_eq B.transpose hT
  refine ⟨L.transpose, ?_⟩
  have h' := congrArg Matrix.transpose hL
  simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using h'

/-- 02.02.01.1：每个矩阵都有全列秩/行满秩适配的秩分解与左右逆。 -/
theorem exists_fullColumnRankReduction {q k : ℕ} (H : Matrix (Fin q) (Fin k) K) :
    ∃ r : FullColumnRankReduction K H, r.omega = H.rank := by
  classical
  obtain ⟨j, hli, B, ⟨hXB, hTid⟩, -⟩ :=
    Q1.Section02_EquivalentReformulation.Tools.PivotFactorization.exists_pivot_factorization
      (K := K) H rfl
  let X : Matrix (Fin q) (Fin H.rank) K := H.submatrix id j
  have hliX : LinearIndependent K X.col := by
    have hcol : X.col = H.col ∘ j := by
      funext i
      rfl
    rw [hcol]
    exact hli
  have hXrank : X.rank = H.rank := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hliX]
    simp
  obtain ⟨XL, hXL⟩ := exists_left_inverse_of_rank_eq X hXrank
  have hBrank : B.rank = H.rank := by
    have hle1 : (B.submatrix id j).rank ≤ B.rank := Matrix.rank_submatrix_le B id j
    have h1 : H.rank ≤ B.rank := by
      simpa [hTid] using hle1
    have h2 : B.rank ≤ H.rank := Matrix.rank_le_height B
    omega
  obtain ⟨C, hBC⟩ := exists_right_inverse_of_rank_eq B hBrank
  let r : FullColumnRankReduction K H := ⟨H.rank, X, B, hXB.symm, XL, hXL, C, hBC⟩
  exact ⟨r, rfl⟩

/-! ## 02.02.01.2 `(5a)` 的坐标形式 -/

/-- 02.02.01.2：`H = X * B` 时，`(5a)` 的 `F`-形式与 `G`-形式等价。
这是旧 `R00_01_03_FullColumnRank` 对应声明的 Section 02 薄封装。 -/
theorem exists_factor_iff_exists_factor_mul {q k ω : ℕ} (X : Matrix (Fin q) (Fin ω) K)
    (B : Matrix (Fin ω) (Fin k) K) (H HA : Matrix (Fin q) (Fin k) K) (hH : H = X * B)
    (XL : Matrix (Fin ω) (Fin q) K) (hXL : XL * X = 1) :
    (∃ F : Matrix (Fin q) (Fin q) K, HA = F * H) ↔
      (∃ G : Matrix (Fin q) (Fin ω) K, HA = G * B) :=
  Q1.Section00_EquivalentReformulation.Subsection01_Compression.FullColumnRank.exists_factor_iff_exists_factor_mul
    X B H HA hH XL hXL

/-! ## 02.02.01.3 压缩恒等式与秩的保持 -/

/-- 02.02.01.3：`P(λ) = Q(λ) * B`。 -/
theorem pencil_eq_mul {q k ω : Type*} [Fintype q] [Fintype k] [Fintype ω]
    (X : Matrix q ω K) (B : Matrix ω k K) (G : Matrix q ω K) (lam : K) :
    lam • (X * B) - G * B = (lam • X - G) * B := by
  simp [Matrix.sub_mul, Matrix.smul_mul]

/-- 02.02.01.3：`Q(λ) = (λ I - F) * X`。 -/
theorem pencilQ_eq {q ω : Type*} [Fintype q] [Fintype ω] [DecidableEq q]
    (X : Matrix q ω K) (F : Matrix q q K) (lam : K) :
    lam • X - F * X = (lam • (1 : Matrix q q K) - F) * X := by
  simp [Matrix.sub_mul, Matrix.smul_mul]

/-- 02.02.01.3：`(M * B).rank = M.rank`（`B` 有右逆 `C`）。 -/
theorem rank_mul_eq_of_mul_eq_one {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n]
    (M : Matrix m n K) (B : Matrix n p K) (C : Matrix p n K) (h : B * C = 1) :
    (M * B).rank = M.rank := by
  have h1 : M * B * C = M := by rw [Matrix.mul_assoc, h, Matrix.mul_one]
  refine le_antisymm (Matrix.rank_mul_le_left M B) ?_
  calc M.rank = (M * B * C).rank := by rw [h1]
    _ ≤ (M * B).rank := Matrix.rank_mul_le_left (M * B) C

/-- 02.02.01.3：`rank P(λ) = rank Q(λ)`。 -/
theorem rank_pencil_eq_rank_pencilQ {q k : Type*} [Fintype q] [Fintype k] {ω : ℕ}
    (X : Matrix q (Fin ω) K) (B : Matrix (Fin ω) k K) (G : Matrix q (Fin ω) K)
    (C : Matrix k (Fin ω) K) (hBC : B * C = 1) (lam : K) :
    (lam • (X * B) - G * B).rank = (lam • X - G).rank := by
  rw [pencil_eq_mul X B G lam]
  exact rank_mul_eq_of_mul_eq_one (lam • X - G) B C hBC

/-! ## 02.02.01.4 `(5b)` 的坐标形式 -/

/-- 02.02.01.4：`(5b)` 对 `P` 与对 `Q` 等价。
这是旧 `R00_01_03_FullColumnRank` 对应声明的 Section 02 薄封装（`G = F * X`）。 -/
theorem spectral_iff_rank_pencilQ {q k ω : ℕ} (X : Matrix (Fin q) (Fin ω) K)
    (B : Matrix (Fin ω) (Fin k) K) (F : Matrix (Fin q) (Fin q) K)
    (C : Matrix (Fin k) (Fin ω) K) (h : B * C = 1) :
    (∀ lam : K, (lam • (X * B) - (F * X) * B).rank = ω) ↔
      (∀ lam : K, (lam • X - F * X).rank = ω) :=
  Q1.Section00_EquivalentReformulation.Subsection01_Compression.FullColumnRank.spectral_iff_rank_pencilQ
    X B F C h

/-- 02.02.01.4：`G`-形式，允许任意满足 `H_A = G * B` 的 `G`。 -/
theorem spectral_iff_rank_pencilQ_of_mul {q k : Type*} [Fintype q] [Fintype k] {ω : ℕ}
    (X : Matrix q (Fin ω) K) (B : Matrix (Fin ω) k K) (G : Matrix q (Fin ω) K)
    (C : Matrix k (Fin ω) K) (hBC : B * C = 1) :
    (∀ lam : K, (lam • (X * B) - G * B).rank = ω) ↔
      (∀ lam : K, (lam • X - G).rank = ω) := by
  refine forall_congr' fun lam => ?_
  rw [pencil_eq_mul, rank_mul_eq_of_mul_eq_one (lam • X - G) B C hBC]

/-! ## 02.02.01.5 由 `(X, G)` 恢复 `H, H_A` -/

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

/-- `rowPairMatrix N A` 就是块列矩阵 `[N  A N]`（列指标 `k ⊕ k`）。 -/
theorem rowPairMatrix_eq_fromCols {n k : Type*} [Fintype n] [Fintype k]
    (N : Matrix n k K) (A : Matrix n n K) :
    rowPairMatrix N A = Matrix.fromCols N (A * N) := by
  ext i j
  cases j <;> rfl

/-- 由内逆恢复自由行：`R = [X_f B, G_f B] M_pair^†`。 -/
def recoveredFreeRows {r n k ω : ℕ}
    (Xf : Matrix (Fin r) (Fin ω) K) (Gf : Matrix (Fin r) (Fin ω) K)
    (B : Matrix (Fin ω) (Fin k) K) (Md : Matrix (Fin k ⊕ Fin k) (Fin n) K) :
    Matrix (Fin r) (Fin n) K :=
  Matrix.fromCols (Xf * B) (Gf * B) * Md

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

end Q1.Section02_EquivalentReformulation.Subsection02_MatrixCompression.FullColumnRank
