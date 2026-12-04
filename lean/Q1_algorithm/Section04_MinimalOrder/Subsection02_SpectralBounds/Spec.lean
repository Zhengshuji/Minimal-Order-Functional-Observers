import Q1.Section04_MinimalOrder.Subsection02_SpectralBounds.R04_02_01_SpectralBounds.Main

/-!
# 04.02.01 谱下界：算法规范

Python `r04_02_01_spectral_bound.spectral_lower_bound` 返回的数值，规范上等于
`lowerBound040201`。这里只固定“输出应等于哪个数学量”；下界本身的证明在 `Q1`。
-/

namespace Q1_algorithm.Section04_MinimalOrder.Subsection02_SpectralBounds

open Q1.Section04_MinimalOrder.Subsection02_SpectralBounds.SpectralBounds040201

/-- Python `spectral_lower_bound` 的规范输出。 -/
noncomputable def specLowerBound {k : ℕ}
    (S : Submodule ℝ ((Fin k → ℝ) × (Fin k → ℝ))) : ℕ :=
  lowerBound040201 S

/-- 规范值与 Q1 的 `lowerBound040201` 定义一致。 -/
theorem specLowerBound_eq {k : ℕ}
    (S : Submodule ℝ ((Fin k → ℝ) × (Fin k → ℝ))) :
    specLowerBound S = lowerBound040201 S := rfl

end Q1_algorithm.Section04_MinimalOrder.Subsection02_SpectralBounds
