import Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.R02_04_02_InputCompressionBounds.Main
import Mathlib

/-!
00.03.01（应为 03.01.02）的 `β` 接口：把结论 20(4) 的显式界
`β ≤ 240 q n^5 L` 与 `q,n ≤ L` 打包，供输入数据构造使用。
-/

open Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.InputCompressionBounds

namespace Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.CoefficientSize


/-- 结论 20(4) 的输入接口：`β` 的显式多项式界及 `q,n ≤ L`。 -/
structure BetaWitness (q n L β : ℕ) : Prop where
  bound : β ≤ 240 * q * n ^ 5 * L
  hq : q ≤ L
  hn : n ≤ L

/-- 由 20(4) 的显式界得到 `β ≤ 240 L^7`（与 03.02.01 的 `beta_le_L_pow` 一致）。 -/
theorem BetaWitness.le_L_pow {q n L β : ℕ} (h : BetaWitness q n L β) :
    β ≤ 240 * L ^ 7 := by
  have hn5 : n ^ 5 ≤ L ^ 5 := Nat.pow_le_pow_left h.hn 5
  have hmain : q * n ^ 5 * L ≤ L ^ 7 := by
    have hq5 : q * n ^ 5 ≤ L * L ^ 5 := Nat.mul_le_mul h.hq hn5
    calc q * n ^ 5 * L ≤ (L * L ^ 5) * L := Nat.mul_le_mul hq5 (le_refl L)
      _ = L ^ 7 := by ring
  calc β ≤ 240 * q * n ^ 5 * L := h.bound
    _ = 240 * (q * n ^ 5 * L) := by ring
    _ ≤ 240 * L ^ 7 := Nat.mul_le_mul (le_refl 240) hmain


end Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.CoefficientSize
