import Q1.Section03_ParametricComplexity.Subsection02_FixedOrder.R03_02_04_XPComplexity.ChartEntries
import Q1.Section03_ParametricComplexity.Subsection02_FixedOrder.R03_02_04_XPComplexity.ChartIndexCard

/-! 03.02.01 的图卡多项式矩阵：把 `chartMatrix` 的条目提升为 `MvPolynomial`。 -/

namespace Q1.Section03_ParametricComplexity.Subsection02_FixedOrder.PivotChart

open Matrix MvPolynomial
open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion
open Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.AttainablePairs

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


/-- `chartPoly` 的每个条目关于 `BlockVar` 的总次数至多 1。 -/
theorem chartPoly_totalDegree_le_one {r₀ r q k ω : ℕ} {d : Type*}
    [Fintype d] [DecidableEq d] (e : Fin r₀ ⊕ Fin r ≃ Fin q)
    (j : Fin ω → Fin k) (D : Matrix d (Fin k ⊕ Fin k) ℚ)
    (a : EquationIndex r₀ r k ω d) (u : Fin ω × Fin k) :
    (chartPoly e j D a u).totalDegree ≤ 1 := by
  rcases a with p | p | p | p
  · by_cases h : p.1 = u.1 ∧ j p.2 = u.2 <;>
      simp [chartPoly, h, MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X,
        MvPolynomial.totalDegree_zero]
  · by_cases h : p.2 = u.2 <;>
      simp [chartPoly, h, MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X,
        MvPolynomial.totalDegree_zero]
  · by_cases h : p.2 = u.2 <;>
      simp [chartPoly, h, MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X,
        MvPolynomial.totalDegree_zero]
  · simp only [chartPoly]
    have h1 : (MvPolynomial.C (D p.2 (Sum.inl u.2)) *
        MvPolynomial.X (Sum.inl (e (Sum.inr p.1), u.1)) :
        MvPolynomial (BlockVar q ω) ℚ).totalDegree ≤ 1 := by
      calc
        _ ≤ (MvPolynomial.C (D p.2 (Sum.inl u.2)) :
              MvPolynomial (BlockVar q ω) ℚ).totalDegree +
            (MvPolynomial.X (Sum.inl (e (Sum.inr p.1), u.1)) :
              MvPolynomial (BlockVar q ω) ℚ).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
        _ = 1 := by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
    have h2 : (MvPolynomial.C (D p.2 (Sum.inr u.2)) *
        MvPolynomial.X (Sum.inr (e (Sum.inr p.1), u.1)) :
        MvPolynomial (BlockVar q ω) ℚ).totalDegree ≤ 1 := by
      calc
        _ ≤ (MvPolynomial.C (D p.2 (Sum.inr u.2)) :
              MvPolynomial (BlockVar q ω) ℚ).totalDegree +
            (MvPolynomial.X (Sum.inr (e (Sum.inr p.1), u.1)) :
              MvPolynomial (BlockVar q ω) ℚ).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
        _ = 1 := by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
    exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le h1 h2)


/-- 把实际行对数据的有理零化子接到图卡多项式矩阵：存在 `D`，其核为行对空间，
并且 `chartPoly` 在该 `D` 上求值回到 `chartMatrix`。 -/
theorem exists_chartPoly_rat {r₀ r n q k ω : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    (e : Fin r₀ ⊕ Fin r ≃ Fin q) (j : Fin ω → Fin k)
    (N : Matrix (Fin n) (Fin k) ℚ) (A : Matrix (Fin n) (Fin n) ℚ)
    (X G : Matrix (Fin q) (Fin ω) ℝ) :
    ∃ (dd : ℕ) (D : Matrix (Fin dd) (Fin k ⊕ Fin k) ℚ),
      (∀ w, D.map (algebraMap ℚ ℝ) *ᵥ w = 0 ↔
        w ∈ rowSpace (rowPairMatrix (N.map (algebraMap ℚ ℝ)) (A.map (algebraMap ℚ ℝ)))) ∧
      ∀ (a : EquationIndex r₀ r k ω (Fin dd)) (u : Fin ω × Fin k),
        MvPolynomial.eval₂ (algebraMap ℚ ℝ)
          (fun z => Sum.elim (fun v : Fin q × Fin ω => X v.1 v.2)
            (fun v : Fin q × Fin ω => G v.1 v.2) z)
          (chartPoly e j D a u) =
        chartMatrix e j X G (D.map (algebraMap ℚ ℝ)) a u := by
  obtain ⟨dd, D, hD⟩ := exists_rat_rowPair_annihilator N A
  exact ⟨dd, D, hD, fun a u => chartPoly_eval e j D X G a u⟩

end Q1.Section03_ParametricComplexity.Subsection02_FixedOrder.PivotChart
