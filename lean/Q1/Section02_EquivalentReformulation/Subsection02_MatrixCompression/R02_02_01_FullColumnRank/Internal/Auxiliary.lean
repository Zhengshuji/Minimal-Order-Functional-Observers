import Q1.Section02_EquivalentReformulation.Subsection02_MatrixCompression.R02_02_01_FullColumnRank.Statements

/-! R02_02_01_FullColumnRank 的辅助引理。 -/

namespace Q1.Section02_EquivalentReformulation.Subsection02_MatrixCompression.FullColumnRank

open Matrix
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs
open Q1.Section02_EquivalentReformulation.Tools.GeneralizedInverse
variable {K : Type*} [Field K]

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

/-- `rowPairMatrix N A` 就是块列矩阵 `[N  A N]`（列指标 `k ⊕ k`）。 -/
theorem rowPairMatrix_eq_fromCols {n k : Type*} [Fintype n] [Fintype k]
    (N : Matrix n k K) (A : Matrix n n K) :
    rowPairMatrix N A = Matrix.fromCols N (A * N) := by
  ext i j
  cases j <;> rfl

end Q1.Section02_EquivalentReformulation.Subsection02_MatrixCompression.FullColumnRank
