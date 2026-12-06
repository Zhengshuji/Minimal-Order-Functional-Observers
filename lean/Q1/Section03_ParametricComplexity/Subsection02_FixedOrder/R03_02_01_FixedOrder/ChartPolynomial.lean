import Q1.Section03_ParametricComplexity.Subsection02_FixedOrder.R03_02_01_FixedOrder.ChartEntries
import Q1.Section03_ParametricComplexity.Subsection02_FixedOrder.R03_02_01_FixedOrder.ChartIndexCard

/-! 03.02.01 的图卡多项式矩阵：把 `chartMatrix` 的条目提升为 `MvPolynomial`。 -/

namespace Q1.Section03_ParametricComplexity.Subsection02_FixedOrder.PivotChart

open Matrix MvPolynomial

noncomputable def chartPoly {r₀ r q k ω : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    (e : Fin r₀ ⊕ Fin r ≃ Fin q) (j : Fin ω → Fin k)
    (D : Matrix d (Fin k ⊕ Fin k) ℚ) :
    Matrix (EquationIndex r₀ r k ω d) (Fin ω × Fin k)
      (MvPolynomial (BlockVar q ω) ℚ) :=
  fun row col =>
    match row with
    | .inl p =>
        if p.1 = col.1 ∧ j p.2 = col.2 then 1 else 0
    | .inr (.inl p) =>
        if p.2 = col.2 then X (Sum.inl (e (Sum.inl p.1), col.1)) else 0
    | .inr (.inr (.inl p)) =>
        if p.2 = col.2 then X (Sum.inr (e (Sum.inl p.1), col.1)) else 0
    | .inr (.inr (.inr p)) =>
        C (D p.2 (Sum.inl col.2)) * X (Sum.inl (e (Sum.inr p.1), col.1)) +
          C (D p.2 (Sum.inr col.2)) * X (Sum.inr (e (Sum.inr p.1), col.1))

/-- `chartPoly` 在实数点上的求值就是 `chartMatrix`。 -/
theorem chartPoly_eval {r₀ r q k ω : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    (e : Fin r₀ ⊕ Fin r ≃ Fin q) (j : Fin ω → Fin k)
    (D : Matrix d (Fin k ⊕ Fin k) ℚ) (X G : Matrix (Fin q) (Fin ω) ℝ) :
    ∀ (a : EquationIndex r₀ r k ω d) (u : Fin ω × Fin k),
      MvPolynomial.eval₂ (algebraMap ℚ ℝ)
        (fun z => Sum.elim (fun v : Fin q × Fin ω => X v.1 v.2)
          (fun v : Fin q × Fin ω => G v.1 v.2) z)
        (chartPoly e j D a u) =
      chartMatrix e j X G (D.map (algebraMap ℚ ℝ)) a u := by
  intro a u
  rw [chartMatrix_entry_eq_chartLhs_single]
  rcases a with p | p | p | p
  · simp only [chartPoly]
    by_cases h : p.1 = u.1 ∧ j p.2 = u.2
    · have hp : (p.1, j p.2) = u := Prod.ext h.1 h.2
      simp [chartLhs, h, hp]
    · have hp : (p.1, j p.2) ≠ u := by
        intro hh
        exact h ⟨congrArg Prod.fst hh, congrArg Prod.snd hh⟩
      simp [chartLhs, h, hp]
  · by_cases h : p.2 = u.2 <;> simp [chartPoly, chartLhs_fixed_single, h]
  · by_cases h : p.2 = u.2 <;> simp [chartPoly, chartLhs_HA_single, h]
  · simp only [chartPoly]
    rw [chartLhs_D_single]
    simp

end Q1.Section03_ParametricComplexity.Subsection02_FixedOrder.PivotChart
