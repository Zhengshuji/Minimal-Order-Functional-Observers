import Q1.Section03_ParametricComplexity.Subsection02_FixedOrder.R03_02_01_FixedOrder.ChartLinearSystem
import Q1.Section03_ParametricComplexity.Subsection02_FixedOrder.R03_02_04_XPComplexity.ChartIndexCard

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


/-- `D` 左块的求和收缩：只有 `x = u.2` 留下 `D(inl u.2) * X i u.1`。 -/
theorem sum_D_mul_single_left {q k ω : ℕ} (X : Matrix (Fin q) (Fin ω) ℝ)
    (u : Fin ω × Fin k) (D : Fin k ⊕ Fin k → ℚ) (i : Fin q) :
    (∑ x, (D (Sum.inl x) : ℝ) *
      (X * (Matrix.of (fun a l => (Pi.single u 1 : Fin ω × Fin k → ℝ) (a, l)))) i x)
      = (D (Sum.inl u.2) : ℝ) * X i u.1 := by
  rw [Finset.sum_eq_single u.2]
  · rw [mul_single_apply]
    simp
  · intro b _ hb
    rw [mul_single_apply]
    simp [hb]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- `D` 右块的求和收缩。 -/
theorem sum_D_mul_single_right {q k ω : ℕ} (G : Matrix (Fin q) (Fin ω) ℝ)
    (u : Fin ω × Fin k) (D : Fin k ⊕ Fin k → ℚ) (i : Fin q) :
    (∑ x, (D (Sum.inr x) : ℝ) *
      (G * (Matrix.of (fun a l => (Pi.single u 1 : Fin ω × Fin k → ℝ) (a, l)))) i x)
      = (D (Sum.inr u.2) : ℝ) * G i u.1 := by
  rw [Finset.sum_eq_single u.2]
  · rw [mul_single_apply]
    simp
  · intro b _ hb
    rw [mul_single_apply]
    simp [hb]
  · intro h
    exact False.elim (h (Finset.mem_univ _))


/-- `D *ᵥ Sum.elim H HA` 拆成左右两个求和。 -/
theorem mulVec_sum_elim {k : ℕ} {d : Type*} [Fintype d] (D : Matrix d (Fin k ⊕ Fin k) ℝ)
    (H HA : Fin k → ℝ) (t : d) :
    (D *ᵥ Sum.elim H HA) t =
      (∑ x, D t (Sum.inl x) * H x) + ∑ x, D t (Sum.inr x) * HA x := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]


/-- `D` 加权图卡分支的求值：`D.map` 作用在单点列上只剩 `u.2` 两个系数。 -/
theorem D_branch_eval {q k ω : ℕ} {d : Type*} [Fintype d] (D : Matrix d (Fin k ⊕ Fin k) ℚ)
    (X G : Matrix (Fin q) (Fin ω) ℝ) (i : Fin q) (u : Fin ω × Fin k) (t : d) :
    (D.map (algebraMap ℚ ℝ) *ᵥ
        Sum.elim ((X * Matrix.of (fun a l => (Pi.single u 1 : Fin ω × Fin k → ℝ) (a,l))) i)
          ((G * Matrix.of (fun a l => (Pi.single u 1 : Fin ω × Fin k → ℝ) (a,l))) i)) t =
      (D t (Sum.inl u.2) : ℝ) * X i u.1 + (D t (Sum.inr u.2) : ℝ) * G i u.1 := by
  rw [mulVec_sum_elim]
  simp [sum_D_mul_single_left, sum_D_mul_single_right]




/-- pivot 行在单点列上的求值：`if p=(u.1,j u.2) then 1 else 0`。 -/
theorem eval_pivot_entry {q k ω : ℕ} (j : Fin ω → Fin k)
    (p : Fin ω × Fin ω) (u : Fin ω × Fin k) :
    MvPolynomial.eval₂ (algebraMap ℚ ℝ)
      (fun z => Sum.elim (fun v : Fin q × Fin ω => (0 : ℝ))
        (fun v : Fin q × Fin ω => (0 : ℝ)) z)
      (if p.1 = u.1 ∧ j p.2 = u.2 then
        (1 : MvPolynomial (BlockVar q ω) ℚ) else 0) =
      (Pi.single u 1 : Fin ω × Fin k → ℝ) (p.1, j p.2) := by
  by_cases h : p.1 = u.1 ∧ j p.2 = u.2
  · have hp : (p.1, j p.2) = u := Prod.ext h.1 h.2
    simp [h, hp]
  · have hp : (p.1, j p.2) ≠ u := by
      intro hh
      exact h ⟨congrArg Prod.fst hh, congrArg Prod.snd hh⟩
    simp [h, hp]


/-- 固定行 `X` 在单点列上的线性式。 -/
theorem chartLhs_fixed_single {r₀ r q k ω : ℕ} {d : Type*}
    [Fintype d] [DecidableEq d] (e : Fin r₀ ⊕ Fin r ≃ Fin q)
    (j : Fin ω → Fin k) (X G : Matrix (Fin q) (Fin ω) ℝ)
    (D : Matrix d (Fin k ⊕ Fin k) ℝ) (p : Fin r₀ × Fin k) (u : Fin ω × Fin k) :
    chartLhs e j X G D (fun q => (Pi.single u 1 : Fin ω × Fin k → ℝ) q)
        (Sum.inr (Sum.inl p)) =
      if p.2 = u.2 then X (e (Sum.inl p.1)) u.1 else 0 := by
  simp only [chartLhs]
  change (X * Matrix.of (fun a l => (Pi.single u 1 : Fin ω × Fin k → ℝ) (a,l)))
      (e (Sum.inl p.1)) p.2 = if p.2 = u.2 then X (e (Sum.inl p.1)) u.1 else 0
  rw [mul_single_apply]

/-- 固定行 `HA` 在单点列上的线性式。 -/
theorem chartLhs_HA_single {r₀ r q k ω : ℕ} {d : Type*}
    [Fintype d] [DecidableEq d] (e : Fin r₀ ⊕ Fin r ≃ Fin q)
    (j : Fin ω → Fin k) (X G : Matrix (Fin q) (Fin ω) ℝ)
    (D : Matrix d (Fin k ⊕ Fin k) ℝ) (p : Fin r₀ × Fin k) (u : Fin ω × Fin k) :
    chartLhs e j X G D (fun q => (Pi.single u 1 : Fin ω × Fin k → ℝ) q)
        (Sum.inr (Sum.inr (Sum.inl p))) =
      if p.2 = u.2 then G (e (Sum.inl p.1)) u.1 else 0 := by
  simp only [chartLhs]
  change (G * Matrix.of (fun a l => (Pi.single u 1 : Fin ω × Fin k → ℝ) (a,l)))
      (e (Sum.inl p.1)) p.2 = if p.2 = u.2 then G (e (Sum.inl p.1)) u.1 else 0
  rw [mul_single_apply]


/-- 实系数 `D` 左块求和收缩。 -/
theorem sum_D_mul_single_left_real {q k ω : ℕ} (X : Matrix (Fin q) (Fin ω) ℝ)
    (u : Fin ω × Fin k) (D : Fin k ⊕ Fin k → ℝ) (i : Fin q) :
    (∑ x, D (Sum.inl x) *
      (X * (Matrix.of (fun a l => (Pi.single u 1 : Fin ω × Fin k → ℝ) (a, l)))) i x)
      = D (Sum.inl u.2) * X i u.1 := by
  rw [Finset.sum_eq_single u.2]
  · rw [mul_single_apply]
    simp
  · intro b _ hb
    rw [mul_single_apply]
    simp [hb]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- 实系数 `D` 右块求和收缩。 -/
theorem sum_D_mul_single_right_real {q k ω : ℕ} (G : Matrix (Fin q) (Fin ω) ℝ)
    (u : Fin ω × Fin k) (D : Fin k ⊕ Fin k → ℝ) (i : Fin q) :
    (∑ x, D (Sum.inr x) *
      (G * (Matrix.of (fun a l => (Pi.single u 1 : Fin ω × Fin k → ℝ) (a, l)))) i x)
      = D (Sum.inr u.2) * G i u.1 := by
  rw [Finset.sum_eq_single u.2]
  · rw [mul_single_apply]
    simp
  · intro b _ hb
    rw [mul_single_apply]
    simp [hb]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- `chartLhs` 的 `D` 行在单点列上的实系数线性式。 -/
theorem chartLhs_D_single {r₀ r q k ω : ℕ} {d : Type*}
    [Fintype d] [DecidableEq d] (e : Fin r₀ ⊕ Fin r ≃ Fin q)
    (j : Fin ω → Fin k) (X G : Matrix (Fin q) (Fin ω) ℝ)
    (D : Matrix d (Fin k ⊕ Fin k) ℝ) (p : Fin r × d) (u : Fin ω × Fin k) :
    chartLhs e j X G D (fun q => (Pi.single u 1 : Fin ω × Fin k → ℝ) q)
        (Sum.inr (Sum.inr (Sum.inr p))) =
      D p.2 (Sum.inl u.2) * X (e (Sum.inr p.1)) u.1 +
        D p.2 (Sum.inr u.2) * G (e (Sum.inr p.1)) u.1 := by
  simp only [chartLhs]
  change (D *ᵥ Sum.elim
      ((X * Matrix.of (fun a l => (Pi.single u 1 : Fin ω × Fin k → ℝ) (a,l))) (e (Sum.inr p.1)))
      ((G * Matrix.of (fun a l => (Pi.single u 1 : Fin ω × Fin k → ℝ) (a,l))) (e (Sum.inr p.1)))) p.2 = _
  rw [mulVec_sum_elim]
  simp [sum_D_mul_single_left_real, sum_D_mul_single_right_real]

end Q1.Section03_ParametricComplexity.Subsection02_FixedOrder.PivotChart
