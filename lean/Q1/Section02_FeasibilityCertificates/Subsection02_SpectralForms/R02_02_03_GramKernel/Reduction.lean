import Q1.Section02_FeasibilityCertificates.Subsection02_SpectralForms.R02_02_03_GramKernel.Auxiliary
import Q1.Section02_FeasibilityCertificates.Subsection02_SpectralForms.R02_02_03_GramKernel.CauchyBinet

/-!
02.02.03 结论 17 的单块行列式恒等式：`det(Bᵀ A B) = det B * det A * det B`。
这是把 `P = Q B` 的 Gram 核化为 `det(BBᵀ) * K_Q` 的代数基础。
-/

open Matrix Polynomial

namespace Q1.Section02_FeasibilityCertificates.Subsection02_SpectralForms.GramKernel

variable {K : Type*} [Field K]

/-- 结论 17 的单块恒等式。 -/
theorem det_transpose_mul_mul {ω : ℕ} (B A : Matrix (Fin ω) (Fin ω) K) :
    (Bᵀ * A * B).det = B.det * A.det * B.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]


/-- 结论 17 的 Cauchy–Binet 求和：`det(B Bᵀ) = ∑_J det(B_J)^2`。 -/
theorem det_mul_transpose_eq_sum_det_sq {ω k : ℕ} (B : Matrix (Fin ω) (Fin k) K) :
    (B * Bᵀ).det
      = ∑ J : Set.powersetCard (Fin k) ω,
          ((B.submatrix id (colEmb J)).det) ^ 2 := by
  rw [Matrix.det_mul_transpose_eq_sum_det_submatrix]
  apply Finset.sum_congr rfl
  intro J _
  simp [colEmb]
  ring

end Q1.Section02_FeasibilityCertificates.Subsection02_SpectralForms.GramKernel
