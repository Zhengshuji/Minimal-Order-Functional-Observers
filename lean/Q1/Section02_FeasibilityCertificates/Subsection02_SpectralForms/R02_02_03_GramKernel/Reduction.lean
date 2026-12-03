import Mathlib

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

end Q1.Section02_FeasibilityCertificates.Subsection02_SpectralForms.GramKernel
