import Mathlib

/-!
Q1/Section02_FeasibilityCertificates/Subsection02_SpectralForms/R02_02_03_GramKernel/Cost.lean

02.02.03 推论 16(1)：计算 Gram 核只需枚举 `ℓ` 元集的 `ω` 元子集，
个数为 `C(ℓ,ω)`，不超过 `2^ℓ`。
-/

open Matrix Polynomial

namespace Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.CauchyBinet.GramKernel

/-- `ℓ` 元集的 `ω` 元子集个数是 `C(ℓ,ω)`。 -/
theorem card_powersetCard_univ (ℓ ω : ℕ) :
    ((Finset.univ : Finset (Fin ℓ)).powersetCard ω).card = ℓ.choose ω := by
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- **推论 16(1)**：列集枚举的代价不超过 `2^ℓ`。 -/
theorem card_powersetCard_le_two_pow (ℓ ω : ℕ) :
    ((Finset.univ : Finset (Fin ℓ)).powersetCard ω).card ≤ 2 ^ ℓ := by
  rw [card_powersetCard_univ]
  exact Nat.choose_le_two_pow ℓ ω

end Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.CauchyBinet.GramKernel
