import Q1.Section02_EquivalentReformulation.Subsection05_RationalComplexity.R02_05_01_RationalTools.Definitions

/-! R02_05_01_RationalTools 的独立命题（初步迁移）。 -/

namespace Q1.Section02_EquivalentReformulation.Subsection05_RationalComplexity.RationalTools

open Matrix
open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.InputEncoding
open Q1.Section02_EquivalentReformulation.Tools.RationalBitLen
open scoped BigOperators
/--
02.05.01.2 有理矩阵基本运算的位长。

原声明注释：02.05.01.2 的第一项：有理矩阵的 `bits` 与 `Bits` 换算。

形式化约定：`bitsMatrix_le_two_mul_BitsMatrix_statement` 与原定理共享完整类型，变量、实例与假设由 `∀` 显式绑定；该声明只表达本条目已形式化的版本。

覆盖范围：本轮为 Section 02 初步结构迁移；原条目的完整边界与语义复核见 [Section 02 迁移记录](../../../../lean/docs/Section02迁移记录.md)。
-/
abbrev bitsMatrix_le_two_mul_BitsMatrix_statement : Prop :=
  ∀ {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℚ),
    bitsMatrix M ≤ 2 * (m * n) * BitsMatrix M

/--
02.05.01.2 有理矩阵基本运算的位长。

形式化约定：`BitsMatrix_mul_le_statement` 与原定理共享完整类型，变量、实例与假设由 `∀` 显式绑定；该声明只表达本条目已形式化的版本。

覆盖范围：本轮为 Section 02 初步结构迁移；原条目的完整边界与语义复核见 [Section 02 迁移记录](../../../../lean/docs/Section02迁移记录.md)。
-/
abbrev BitsMatrix_mul_le_statement : Prop :=
  ∀ {m t n : ℕ} (X : Matrix (Fin m) (Fin t) ℚ)
    (Y : Matrix (Fin t) (Fin n) ℚ),
    BitsMatrix (X * Y) ≤ (t + 1) * (BitsMatrix X + BitsMatrix Y + 1)

/--
02.05.01.2 有理矩阵基本运算的位长。

形式化约定：`BitsMatrix_add_le_statement` 与原定理共享完整类型，变量、实例与假设由 `∀` 显式绑定；该声明只表达本条目已形式化的版本。

覆盖范围：本轮为 Section 02 初步结构迁移；原条目的完整边界与语义复核见 [Section 02 迁移记录](../../../../lean/docs/Section02迁移记录.md)。
-/
abbrev BitsMatrix_add_le_statement : Prop :=
  ∀ {m n : ℕ} (X Y : Matrix (Fin m) (Fin n) ℚ),
    BitsMatrix (X + Y) ≤ 1 + BitsMatrix X + BitsMatrix Y

/--
02.05.01.2 有理矩阵基本运算的位长。

形式化约定：`BitsMatrix_transpose_statement` 与原定理共享完整类型，变量、实例与假设由 `∀` 显式绑定；该声明只表达本条目已形式化的版本。

覆盖范围：本轮为 Section 02 初步结构迁移；原条目的完整边界与语义复核见 [Section 02 迁移记录](../../../../lean/docs/Section02迁移记录.md)。
-/
abbrev BitsMatrix_transpose_statement : Prop :=
  ∀ {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ),
    BitsMatrix Mᵀ = BitsMatrix M

/--
02.05.01.2 有理矩阵基本运算的位长。

形式化约定：`BitsMatrix_fromRows_fin_le_statement` 与原定理共享完整类型，变量、实例与假设由 `∀` 显式绑定；该声明只表达本条目已形式化的版本。

覆盖范围：本轮为 Section 02 初步结构迁移；原条目的完整边界与语义复核见 [Section 02 迁移记录](../../../../lean/docs/Section02迁移记录.md)。
-/
abbrev BitsMatrix_fromRows_fin_le_statement : Prop :=
  ∀ {m p n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (B : Matrix (Fin p) (Fin n) ℚ),
    BitsMatrix ((Matrix.reindex finSumFinEquiv (Equiv.refl (Fin n))) (Matrix.fromRows A B)) ≤
      max (BitsMatrix A) (BitsMatrix B)

/--
02.05.01.2 有理矩阵基本运算的位长。

形式化约定：`BitsMatrix_fromCols_fin_le_statement` 与原定理共享完整类型，变量、实例与假设由 `∀` 显式绑定；该声明只表达本条目已形式化的版本。

覆盖范围：本轮为 Section 02 初步结构迁移；原条目的完整边界与语义复核见 [Section 02 迁移记录](../../../../lean/docs/Section02迁移记录.md)。
-/
abbrev BitsMatrix_fromCols_fin_le_statement : Prop :=
  ∀ {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (B : Matrix (Fin m) (Fin p) ℚ),
    BitsMatrix ((Matrix.reindex (Equiv.refl (Fin m)) finSumFinEquiv) (Matrix.fromCols A B)) ≤
      max (BitsMatrix A) (BitsMatrix B)

/--
02.05.01.2 有理矩阵基本运算的位长。

形式化约定：`BitsMatrixInt_rowClear_le_statement` 与原定理共享完整类型，变量、实例与假设由 `∀` 显式绑定；该声明只表达本条目已形式化的版本。

覆盖范围：本轮为 Section 02 初步结构迁移；原条目的完整边界与语义复核见 [Section 02 迁移记录](../../../../lean/docs/Section02迁移记录.md)。
-/
abbrev BitsMatrixInt_rowClear_le_statement : Prop :=
  ∀ {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ),
    BitsMatrixInt (rowClear M) ≤ (n + 1) * BitsMatrix M

/--
02.05.01.3 Hadamard 行列式界。

形式化约定：`hadamard_det_bound_statement` 与原定理共享完整类型，变量、实例与假设由 `∀` 显式绑定；该声明只表达本条目已形式化的版本。

覆盖范围：本轮为 Section 02 初步结构迁移；原条目的完整边界与语义复核见 [Section 02 迁移记录](../../../../lean/docs/Section02迁移记录.md)。
-/
abbrev hadamard_det_bound_statement : Prop :=
  ∀ {s : ℕ} (D : Matrix (Fin s) (Fin s) ℤ) {B : ℕ}
    (hB : ∀ i j, |D i j| ≤ (B : ℤ)),
    |(D.det : ℝ)| ≤ (Real.sqrt (s : ℝ)) ^ s * (B : ℝ) ^ s

end Q1.Section02_EquivalentReformulation.Subsection05_RationalComplexity.RationalTools
