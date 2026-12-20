import Mathlib.Algebra.MvPolynomial.Funext

/-! 06.02.02 的共同非零点：每个前缀一个非零多项式，取乘积一次选点。 -/

namespace Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.PrefixCriterion

/-- 非零多元多项式在无限域上有非零点。 -/
theorem exists_eval_ne_zero_of_ne_zero {K σ : Type*} [Field K] [Infinite K]
    (P : MvPolynomial σ K) (hP : P ≠ 0) :
    ∃ x : σ → K, MvPolynomial.eval x P ≠ 0 := by
  by_contra h
  push_neg at h
  exact hP (MvPolynomial.funext (fun x => by simpa using h x))

/-- 有限族的非零多项式有共同非零点。 -/
theorem exists_forall_eval_ne_zero {K σ ι : Type*} [Field K] [Infinite K]
    [Fintype ι] (P : ι → MvPolynomial σ K) (hP : ∀ i, P i ≠ 0) :
    ∃ x : σ → K, ∀ i, MvPolynomial.eval x (P i) ≠ 0 := by
  classical
  let Q : MvPolynomial σ K := ∏ i, P i
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hP i)
  obtain ⟨x, hx⟩ := exists_eval_ne_zero_of_ne_zero Q hQ
  refine ⟨x, fun i hi => hx ?_⟩
  have hprod : MvPolynomial.eval x Q = ∏ i, MvPolynomial.eval x (P i) := by
    simp [Q]
  rw [hprod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) hi

/-- 每个前缀由自己的非零多项式保证时，取乘积可一次选到共同点。 -/
theorem exists_common_witness_of_prefix_polynomials {K σ ι : Type*}
    [Field K] [Infinite K] [Fintype ι]
    (P : ι → MvPolynomial σ K) (hP : ∀ i, P i ≠ 0)
    (Valid : ι → Prop)
    (hvalid : ∀ (x : σ → K) (i : ι),
      MvPolynomial.eval x (P i) ≠ 0 → Valid i) :
    ∃ x : σ → K, ∀ i, Valid i := by
  obtain ⟨x, hx⟩ := exists_forall_eval_ne_zero P hP
  exact ⟨x, fun i => hvalid x i (hx i)⟩

end Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.PrefixCriterion
