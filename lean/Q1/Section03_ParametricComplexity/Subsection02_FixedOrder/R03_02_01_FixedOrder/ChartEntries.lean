import Q1.Section03_ParametricComplexity.Subsection02_FixedOrder.R03_02_01_FixedOrder.ChartLinearSystem

/-! 03.02.01 的条目级接口：图卡矩阵条目与单点列乘法。 -/

namespace Q1.Section03_ParametricComplexity.Subsection02_FixedOrder.PivotChart

open Matrix

/-- `chartMatrix` 的条目等于对应单点列上的线性式。 -/
theorem chartMatrix_entry_eq_chartLhs_single {r₀ r q k ω : ℕ} {d : Type*}
    [Fintype d] [DecidableEq d] (e : Fin r₀ ⊕ Fin r ≃ Fin q)
    (j : Fin ω → Fin k) (X G : Matrix (Fin q) (Fin ω) ℝ)
    (D : Matrix d (Fin k ⊕ Fin k) ℝ) (a : EquationIndex r₀ r k ω d)
    (u : Fin ω × Fin k) :
    chartMatrix e j X G D a u =
      chartLhs e j X G D (fun p => (Pi.single u 1 : Fin ω × Fin k → ℝ) p) a := by
  have h := congrFun (chartMatrix_mulVec_eq_chartLhs e j X G D
    (Pi.single u 1)) a
  simpa [Matrix.mulVec_single_one] using h

end Q1.Section03_ParametricComplexity.Subsection02_FixedOrder.PivotChart
