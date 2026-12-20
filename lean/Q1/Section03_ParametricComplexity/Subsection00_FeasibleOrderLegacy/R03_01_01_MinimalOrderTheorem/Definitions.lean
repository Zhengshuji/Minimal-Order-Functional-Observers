import Q1.Section00_EquivalentReformulation.Subsection01_Compression.R00_01_02_CompressionCriterion.Definitions

/-!
`Q1/Section01_OrderProperties/Subsection01_Monotonicity/R01_01_01_OrderMonotonicity/Definitions.lean`

04.01.01 的定义层：`DEC`（`r` 个自由行的可行性）。
-/

namespace Q1.Section03_ParametricComplexity.Subsection00_FeasibleOrderLegacy.MinimalOrderTheorem

open Matrix
open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion

variable {K : Type*} [Field K]

/-- [Definition] `r` 个自由行的 `DEC`：存在 `R`，使 `L = [L₀; R]` 满足 (5a)(5b)。 -/
def DEC {p r0 n : ℕ}
    (C : Matrix (Fin p) (Fin n) K) (A : Matrix (Fin n) (Fin n) K)
    (L0 : Matrix (Fin r0) (Fin n) K) (r : ℕ) : Prop :=
  ∃ R : Matrix (Fin r) (Fin n) K,
    let L := Matrix.fromRows L0 R
    rawAlgebraic C (C * A) L (L * A) ∧ rawSpectral C (C * A) L (L * A)

end Q1.Section03_ParametricComplexity.Subsection00_FeasibleOrderLegacy.MinimalOrderTheorem
