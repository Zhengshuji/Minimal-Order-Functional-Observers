import Mathlib

/-!
# Bareiss 分式无关消元：定义层

定义有理/整数矩阵的子式、2×2/3×3 带符号子式、Bareiss 分子与带除数的
Bareiss 步。这些定义只依赖 Mathlib；代数恒等式与一般精确除法证明在
`Q1.Complexity.Rational.Proofs.BareissBase` 与后续模块。
-/

namespace Q1.Complexity.Rational.Bareiss

open Matrix

variable {R : Type*} [CommRing R]

/-- The ω × ω **minor** of `M` cut out by the row map `r` and the column map
`c`: the determinant of the corresponding submatrix.

`r` and `c` need not be injective; nothing below uses injectivity. -/
noncomputable def bMinor {m n : Type*} (M : Matrix m n R) {ω : ℕ}
    (r : Fin ω → m) (c : Fin ω → n) : R :=
  (M.submatrix r c).det

/-- The bordered 2 × 2 **minor** `det [[a_kk, a_kj], [a_ik, a_ij]]`.

It is the entry produced by the Bareiss step at pivot `(k,k)` when the previous
pivot is `1`; with `k = 0` it is the 2 × 2 minor of rows `{0,i}` and columns
`{0,j}`. -/
noncomputable def bMinor2 {N : ℕ} (M : Matrix (Fin N) (Fin N) R) (k i j : Fin N) : R :=
  (!![M k k, M k j; M i k, M i j]).det

/-- The bordered 3 × 3 **minor** `det [[a_kk, a_kl, a_kj], [a_lk, a_ll, a_lj],
[a_ik, a_il, a_ij]]`, i.e. the entry produced by the step at pivot `(l,l)` when
the previous pivot is the corresponding 2 × 2 minor. -/
noncomputable def bMinor3 {N : ℕ} (M : Matrix (Fin N) (Fin N) R) (k l i j : Fin N) : R :=
  (!![M k k, M k l, M k j; M l k, M l l, M l j; M i k, M i l, M i j]).det

/-- The **numerator** of the Bareiss step at pivot `(k,k)`:
`a_kk a_ij - a_ik a_kj`.

This is the whole algebraic content of a fraction-free step; the step divides it
by the *previous* pivot `a_{k-1,k-1}` (by `1` for `k = 0`). -/
def bStepNum {N : ℕ} (M : Matrix (Fin N) (Fin N) R) (k i j : Fin N) : R :=
  M k k * M i j - M i k * M k j

/-- One **Bareiss step**, the previous pivot `d` left as a parameter:
`a_ij ↦ (a_kk a_ij - a_ik a_kj) / d`.

`bStepNum` and `bStep` are kept separate because *exactness* (the divisibility of
`bStepNum` by `d`) is a statement about the numerator alone, and is what the
theorems below establish; `bStep` is only meaningful once that is proved. -/
def bStep {N : ℕ} [Div R] (M : Matrix (Fin N) (Fin N) R) (d : R) (k i j : Fin N) : R :=
  bStepNum M k i j / d


end Q1.Complexity.Rational.Bareiss
