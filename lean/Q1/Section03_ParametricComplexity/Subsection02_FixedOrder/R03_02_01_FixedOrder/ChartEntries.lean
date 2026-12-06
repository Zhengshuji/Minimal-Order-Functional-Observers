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

/-- `X * Pi.single u 1` 的条目：只有 `l = u.2` 时留下 `X i u.1`。 -/
theorem mul_single_apply {q k ω : ℕ} (X : Matrix (Fin q) (Fin ω) ℝ)
    (u : Fin ω × Fin k) (i : Fin q) (l : Fin k) :
    (X * (Matrix.of (fun a l => (Pi.single u 1 : Fin ω × Fin k → ℝ) (a, l)))) i l =
      if l = u.2 then X i u.1 else 0 := by
  rw [Matrix.mul_apply]
  by_cases hl : l = u.2
  · subst hl
    rw [Finset.sum_eq_single u.1]
    · simp
    · intro b _ hb
      have hne : (b, u.2) ≠ u := by
        intro h
        exact hb (congrArg Prod.fst h)
      simp [Pi.single_eq_of_ne hne]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  · have hzero : ∀ x, X i x *
        (Pi.single u 1 : Fin ω × Fin k → ℝ) (x, l) = 0 := by
      intro x
      have hne : (x, l) ≠ u := by
        intro h
        exact hl (congrArg Prod.snd h)
      simp [Pi.single_eq_of_ne hne]
    simp [hzero, hl]

end Q1.Section03_ParametricComplexity.Subsection02_FixedOrder.PivotChart
