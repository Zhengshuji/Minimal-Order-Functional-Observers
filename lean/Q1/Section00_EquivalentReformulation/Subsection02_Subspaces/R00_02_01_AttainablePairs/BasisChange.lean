import Mathlib
import Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.R00_02_01_AttainablePairs.MatrixBridge
import Q1.Tools.RowSpace

/-!
基变换（00.02.01 Claim 4）：`T' = T · diag(Q,Q)`，且 `d₀` 在可逆换基下不变。
-/

namespace Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.AttainablePairs

open Module LinearMap Matrix

variable {K : Type*} [Field K]
variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]

/-- 行向量右乘 `N`：`x ↦ x N`。 -/
def rowMul (N : Matrix n k K) : (n → K) →ₗ[K] (k → K) :=
  N.transpose.mulVecLin

/-- 换基 `N ↦ N * Q` 对应左复合 `rowMul Q`。 -/
theorem rowMul_mul (N : Matrix n k K) (Q : Matrix k k K) :
    rowMul (N * Q) = (rowMul Q).comp (rowMul N) := by
  ext x
  simp [rowMul, Matrix.transpose_mul, Matrix.mulVecLin_mul]

/-- 可逆 `Q` 给出的行向量线性等价。 -/
noncomputable def rowMulEquiv (Q : Matrix k k K) (hQ : IsUnit Q.det) : (k → K) ≃ₗ[K] (k → K) :=
  LinearEquiv.ofLinearMap (rowMul Q) (rowMul Q⁻¹)
    (by
      rw [← rowMul_mul (Q⁻¹) Q, Matrix.nonsing_inv_mul Q hQ]
      ext x
      simp [rowMul])
    (by
      rw [← rowMul_mul Q Q⁻¹, Matrix.mul_nonsing_inv Q hQ]
      ext x
      simp [rowMul])

/-- 可逆换基给出的行向量线性等价在点上的作用。 -/
theorem rowMulEquiv_apply (Q : Matrix k k K) (hQ : IsUnit Q.det) (x : k → K) :
    rowMulEquiv Q hQ x = rowMul Q x :=
  rfl

end Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.AttainablePairs
