import Q1.Section03_ParametricComplexity.Subsection02_FixedOrder.R03_02_01_FixedOrder.ChartLinearSystem

/-! 03.02.01 的图卡变量与方程计数。 -/

namespace Q1.Section03_ParametricComplexity.Subsection02_FixedOrder.PivotChart

open Matrix

/-- 图卡的块变量：`X` 与 `G` 的条目。 -/
abbrev BlockVar (q ω : ℕ) := (Fin q × Fin ω) ⊕ (Fin q × Fin ω)

/-- 图卡变量：块变量加上频率系数。 -/
abbrev ChartVar (q ω : ℕ) := BlockVar q ω ⊕ Fin (2 * ω)

/-- 方程索引的基数：`ω² + r₀k + r₀k + r d`。 -/
theorem card_equationIndex {r₀ r k ω : ℕ} {d : Type*} [Fintype d] :
    Fintype.card (EquationIndex r₀ r k ω d) = ω * ω + r₀ * k + r₀ * k + r * Fintype.card d := by
  simp [EquationIndex, Fintype.card_sum, Fintype.card_prod]
  ring

/-- 块变量的基数：`2 q ω`。 -/
theorem card_blockVar (q ω : ℕ) : Fintype.card (BlockVar q ω) = 2 * q * ω := by
  simp [BlockVar]
  ring

/-- 图卡变量的基数：`2 q ω + 2ω`。 -/
theorem card_chartVar (q ω : ℕ) : Fintype.card (ChartVar q ω) = 2 * q * ω + 2 * ω := by
  simp [ChartVar, BlockVar]
  ring

end Q1.Section03_ParametricComplexity.Subsection02_FixedOrder.PivotChart
