import Mathlib

/-! 06.01.01 的证明起点。剩余步骤见同目录 TODO_LEAN.md。 -/

namespace Q1.Section06_Kronecker.Subsection01_GeometricReduction.GeometricReduction060101

theorem kernel_le_of_preimage {K E V : Type*} [Field K] [AddCommGroup E]
    [Module K E] [AddCommGroup V] [Module K V] (ρ : E →ₗ[K] V)
    (O : Submodule K E) (W : Submodule K V) (h : W.comap ρ = O) :
    LinearMap.ker ρ ≤ O := by
  rw [← h]
  intro x hx
  change ρ x ∈ W
  rw [LinearMap.mem_ker.mp hx]
  exact W.zero_mem

/-- 输出注入在 C 的零化子上保持压缩作用。 -/
theorem outputInjection_mul_annihilator {K : Type*} [Field K] {n p k : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin p) (Fin n) K)
    (J : Matrix (Fin n) (Fin p) K) (N : Matrix (Fin n) (Fin k) K)
    (hC : C * N = 0) : (A + J * C) * N = A * N := by
  rw [Matrix.add_mul, Matrix.mul_assoc J C N, hC, Matrix.mul_zero, add_zero]

/-- 对 C 已消失的列，第二层观测方程在输出注入前后等价。 -/
theorem outputInjection_annihilator_iff {K : Type*} [Field K] {n p k : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin p) (Fin n) K)
    (J : Matrix (Fin n) (Fin p) K) (N : Matrix (Fin n) (Fin k) K)
    (hC : C * N = 0) :
    (C * (A + J * C)) * N = 0 ↔ (C * A) * N = 0 := by
  rw [Matrix.mul_assoc, outputInjection_mul_annihilator A C J N hC, Matrix.mul_assoc]

end Q1.Section06_Kronecker.Subsection01_GeometricReduction.GeometricReduction060101
