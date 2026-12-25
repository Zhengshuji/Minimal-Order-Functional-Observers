import Q1.Complexity.Rational.Definitions
import Q1.Complexity.Rational.Bareiss.Statements

/-!
# 02.05.01 有理线性代数：独立陈述（位长基础部分）
-/

namespace Q1.Complexity.Rational

open Matrix
open Q1.Complexity.InputEncoding

/-- 02.05.01 §3.2：有理矩阵的 `bits` 与 `Bits` 换算。 -/
abbrev bitsMatrix_le_two_mul_BitsMatrix_statement : Prop :=
  ∀ {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ),
    bitsMatrix M ≤ 2 * (m * n) * BitsMatrix M

/-- 02.05.01 §3.3：Hadamard 行列式界。 -/
abbrev hadamard_det_bound_statement : Prop :=
  ∀ {s : ℕ} (D : Matrix (Fin s) (Fin s) ℤ) {B : ℕ}
    (hB : ∀ i j, |D i j| ≤ (B : ℤ)),
    |(D.det : ℝ)| ≤ (Real.sqrt (s : ℝ)) ^ s * (B : ℝ) ^ s

/-- 02.05.01 §3.2：有理矩阵乘法的 `Bits` 界。 -/
abbrev BitsMatrix_mul_le_statement : Prop :=
  ∀ {m t n : ℕ} (X : Matrix (Fin m) (Fin t) ℚ)
    (Y : Matrix (Fin t) (Fin n) ℚ),
    BitsMatrix (X * Y) ≤ (t + 1) * (BitsMatrix X + BitsMatrix Y + 1)

/-- 02.05.01 §3.2：有理矩阵加法的 `Bits` 界。 -/
abbrev BitsMatrix_add_le_statement : Prop :=
  ∀ {m n : ℕ} (X Y : Matrix (Fin m) (Fin n) ℚ),
    BitsMatrix (X + Y) ≤ 1 + BitsMatrix X + BitsMatrix Y

/-- 02.05.01 §3.2：转置不改变 `Bits`。 -/
abbrev BitsMatrix_transpose_statement : Prop :=
  ∀ {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ),
    BitsMatrix Mᵀ = BitsMatrix M

/-- 02.05.01 §3.2：按行拼接不增加 `Bits`。 -/
abbrev BitsMatrix_fromRows_fin_le_statement : Prop :=
  ∀ {m p n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (B : Matrix (Fin p) (Fin n) ℚ),
    BitsMatrix ((Matrix.reindex finSumFinEquiv (Equiv.refl (Fin n))) (Matrix.fromRows A B)) ≤
      max (BitsMatrix A) (BitsMatrix B)

/-- 02.05.01 §3.2：按列拼接不增加 `Bits`。 -/
abbrev BitsMatrix_fromCols_fin_le_statement : Prop :=
  ∀ {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (B : Matrix (Fin m) (Fin p) ℚ),
    BitsMatrix ((Matrix.reindex (Equiv.refl (Fin m)) finSumFinEquiv) (Matrix.fromCols A B)) ≤
      max (BitsMatrix A) (BitsMatrix B)

/-- 02.05.01 §3.2：逐行清分母后的整数矩阵 `Bits` 界。 -/
abbrev BitsMatrixInt_rowClear_le_statement : Prop :=
  ∀ {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ),
    BitsMatrixInt (rowClear M) ≤ (n + 1) * BitsMatrix M

/-- 02.05.01 §3.5：`RowBasis` 输出最大分量位长不超过输入。 -/
abbrev BitsMatrix_rowBasis_le_statement : Prop :=
  ∀ {m k : ℕ} (H : Matrix (Fin m) (Fin k) ℚ),
    BitsMatrix (rowBasis H) ≤ BitsMatrix H

/-- 02.05.01 §3.5：`RowBasis` 输出总位长不超过输入。 -/
abbrev bitsMatrix_rowBasis_le_statement : Prop :=
  ∀ {m k : ℕ} (H : Matrix (Fin m) (Fin k) ℚ),
    bitsMatrix (rowBasis H) ≤ bitsMatrix H

/-- 02.05.01 §3.5：`SumBasis` 输出的最大分量位长不超过输入最大值。 -/
abbrev BitsMatrix_sumBasis_le_statement : Prop :=
  ∀ {mA mB n : ℕ} (A : Matrix (Fin mA) (Fin n) ℚ)
    (B : Matrix (Fin mB) (Fin n) ℚ),
    BitsMatrix (sumBasis A B) ≤ max (BitsMatrix A) (BitsMatrix B)

/-- 02.05.01 §3.5：`SumBasis` 输出总位长不超过输入总位长之和。 -/
abbrev bitsMatrix_sumBasis_le_statement : Prop :=
  ∀ {mA mB n : ℕ} (A : Matrix (Fin mA) (Fin n) ℚ)
    (B : Matrix (Fin mB) (Fin n) ℚ),
    bitsMatrix (sumBasis A B) ≤ bitsMatrix A + bitsMatrix B

/-- 02.05.01 §3.1：基扩张工具在行满秩时返回可逆矩阵并保持前 r 行。 -/
abbrev basisExtension_spec_statement : Prop :=
  ∀ {K : Type*} [Field K] {r n : ℕ} (R : Matrix (Fin r) (Fin n) K) (hrn : r ≤ n),
    LinearIndependent K (fun i : Fin r => R i) →
    (basisExtension R hrn).det ≠ 0 ∧
      ∀ i : Fin r, (basisExtension R hrn) (Fin.castLE hrn i) = R i

/-- 02.05.01 §3.1：商空间基工具在 `W₀ ≤ W` 时返回 `W` 内的互补行族。 -/
abbrev quotientBasis_spec_statement : Prop :=
  ∀ {K : Type*} [Field K] {n : ℕ} (W0 W : Submodule K (Fin n → K)),
    W0 ≤ W →
    (∀ i, quotientBasis W0 W i ∈ W) ∧
    Submodule.span K (Set.range (quotientBasis W0 W)) ⊔ W0 = W ∧
    Submodule.span K (Set.range (quotientBasis W0 W)) ⊓ W0 = ⊥

/-- 02.05.01 §3.1：行基矩阵的行向量线性无关。 -/
abbrev rowBasis_linearIndependent_statement : Prop :=
  ∀ {K : Type*} [Field K] {q : Type*} [Fintype q] [DecidableEq q] {k : ℕ}
    (H : Matrix q (Fin k) K),
    LinearIndependent K (fun i => rowBasis H i)

/-- 02.05.01 §3.1：核基矩阵的列向量线性无关。 -/
abbrev kernelBasis_linearIndependent_statement : Prop :=
  ∀ {K : Type*} [Field K] {m n : ℕ} (M : Matrix (Fin m) (Fin n) K),
    LinearIndependent K
      (fun j : Fin (Module.finrank K ↥(LinearMap.ker M.mulVecLin)) =>
        (fun i : Fin n => kernelBasis M i j))

end Q1.Complexity.Rational
