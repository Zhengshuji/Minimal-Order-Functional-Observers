import Mathlib
import Q1.Complexity.Rational.Bareiss.Definitions

/-!
# Bareiss 分式无关消元：代数基础

从旧归档 `BareissBase` 迁移的有理/整数 Bareiss 消元核心定义与代数恒等式：
带符号子式、Bareiss 步、2×2/3×3 基础情形、Sylvester（Desnanot–Jacobi）恒等式
以及第一步精确除法。一般 N×N 的精确除法归纳与高度界尚未在这里完成。
-/

namespace Q1.Complexity.Rational.Bareiss

open Matrix




/-! ## 1.  Minors and the Bareiss step -/

variable {R : Type*} [CommRing R]

/-! ## 2.  Step 0: the numerator is the 2 × 2 bordered minor -/

/-- **Step 0 of Bareiss is the 2 × 2 bordered minor**, in every dimension and
for all `i j`.  No hypothesis whatsoever: both sides are the 2 × 2
determinant `a00 a_ij - a_i0 a_0j`.  This is the `k = 0` instance of the minor
identity and the base of its induction. -/
theorem bStepNum_zero_eq_minor2 {N : ℕ} (M : Matrix (Fin (N + 1)) (Fin (N + 1)) R)
    (i j : Fin (N + 1)) : bStepNum M 0 i j = bMinor2 M 0 i j := by
  simp [bStepNum, bMinor2, Matrix.det_fin_two]
  ring

/-- **The 2 × 2 case.**  For a 2 × 2 integer matrix the whole algorithm is one
step, with divisor `a_{-1,-1} = 1`; the result at `(1,1)` is `det M`. -/
theorem bareiss_two_two (M : Matrix (Fin 2) (Fin 2) ℤ) :
    bStep M 1 0 1 1 = M.det := by
  simp [bStep, bStepNum, Matrix.det_fin_two]
  ring

/-- **The 2 × 2 exact-division lemma.**  The numerator of the (unique) step of
the 2 × 2 algorithm is divisible by the previous pivot, which is `1`.

Deliberately vacuous: it records that the 2 × 2 case needs no hypothesis at
all, and that the first non-vacuous exactness statement is
`bareiss_step_one_dvd` below. -/
theorem bareiss_two_dvd (M : Matrix (Fin 2) (Fin 2) ℤ) (i j : Fin 2) :
    (1 : ℤ) ∣ bStepNum M 0 i j :=
  one_dvd _

/-- The 3 × 3 bordered minor with `k = 0`, `l = 1`, `i = j = 2` is `det A`. -/
theorem bMinor3_last (A : Matrix (Fin 3) (Fin 3) R) : bMinor3 A 0 1 2 2 = A.det := by
  simp [bMinor3, Matrix.det_fin_three]

/-! ## 3.  Step 1: Sylvester / Desnanot–Jacobi in bordered form -/

/-- **Sylvester's identity, bordered form.**  In every dimension and for all
`i j`,

`a11^(1) * a_ij^(1) - a_i1^(1) * a_1j^(1) = a00 * det A[{0,1,i},{0,1,j}]`,

where `a_uv^(1) = det A[{k,u},{k,v}] = bMinor2 M k u v` is what step 0 produced.

Equivalently: the numerator of the step at pivot `(1,1)` is `a00` times the
3 × 3 bordered minor, so dividing by `a00` — which is exactly what the
algorithm does, `a00` preceding `a11^(1)` in the pivot sequence — leaves that
3 × 3 minor.  No injectivity of the indices is assumed; for `i, j ≤ 1` both
sides degenerate consistently. -/
theorem sylvester_two {N : ℕ} (M : Matrix (Fin (N + 1)) (Fin (N + 1)) R)
    (i j : Fin (N + 1)) :
    bMinor2 M 0 1 1 * bMinor2 M 0 i j - bMinor2 M 0 i 1 * bMinor2 M 0 1 j =
      M 0 0 * bMinor3 M 0 1 i j := by
  simp [bMinor2, bMinor3, Matrix.det_fin_two, Matrix.det_fin_three]
  ring

/-- **The 3 × 3 minor identity** in the `Fin 3` spelling used by the appendix:
for `b_uv = a00 a_uv - a_u0 a_0v`, `b11 b22 - b21 b12 = a00 * det A`. -/
theorem sylvester_three (A : Matrix (Fin 3) (Fin 3) R) :
    bMinor2 A 0 1 1 * bMinor2 A 0 2 2 - bMinor2 A 0 2 1 * bMinor2 A 0 1 2 =
      A 0 0 * A.det := by
  simp [bMinor2, Matrix.det_fin_two, Matrix.det_fin_three]
  ring

/-- **Exact division at step 1.**  The step-1 numerator is divisible by `a00`,
with the 3 × 3 bordered minor as explicit witness. -/
theorem bareiss_step_one_dvd {N : ℕ} (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℤ)
    (i j : Fin (N + 1)) :
    M 0 0 ∣ bMinor2 M 0 1 1 * bMinor2 M 0 i j - bMinor2 M 0 i 1 * bMinor2 M 0 1 j :=
  ⟨_, sylvester_two M i j⟩

/-- **The exact-division lemma at step 1**, quotient form: for `a00 ≠ 0` the
quotient is the 3 × 3 bordered minor, i.e. the tableau entry after the second
step *is* the minor.  This is where the hypothesis `Δ1 = a00 ≠ 0` enters. -/
theorem bareiss_step_one_exact {N : ℕ} (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℤ)
    (i j : Fin (N + 1)) (h : M 0 0 ≠ 0) :
    (bMinor2 M 0 1 1 * bMinor2 M 0 i j - bMinor2 M 0 i 1 * bMinor2 M 0 1 j) / M 0 0 =
      bMinor3 M 0 1 i j := by
  rw [sylvester_two M i j, Int.mul_ediv_cancel_left _ h]

/-- **The 3 × 3 algorithm is correct.**  For a 3 × 3 integer matrix with
`a00 ≠ 0`, the last entry produced by the two Bareiss steps is `det A`. -/
theorem bareiss_three_two_two (A : Matrix (Fin 3) (Fin 3) ℤ) (h : A 0 0 ≠ 0) :
    (bMinor2 A 0 1 1 * bMinor2 A 0 2 2 - bMinor2 A 0 2 1 * bMinor2 A 0 1 2) / A 0 0 =
      A.det := by
  rw [sylvester_three, Int.mul_ediv_cancel_left _ h]


end Q1.Complexity.Rational.Bareiss
