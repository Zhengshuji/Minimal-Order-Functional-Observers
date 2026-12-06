import Mathlib

/-! 05.02.02 的证明起点。剩余步骤见同目录 TODO_LEAN.md。 -/

namespace Q1.Section05_FibreGeometry.Subsection02_BadSets.StratifiedClosure050202

theorem no_feasible_iff_subset {X : Type*} (compatible bad : Set X) :
    (¬ ∃ x ∈ compatible, x ∉ bad) ↔ compatible ⊆ bad := by
  classical
  constructor
  · intro h x hx
    by_contra hb
    exact h ⟨x, hx, hb⟩
  · rintro h ⟨x, hx, hb⟩
    exact hb (h hx)


/-- 列线性相关等价于 `mulVec` 非单射。 -/
theorem not_mulVec_injective_of_not_linearIndependent {K : Type*} [Field K]
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) K)
    (h : ¬ LinearIndependent K A.col) : ¬ Function.Injective A.mulVec := by
  rwa [Matrix.mulVec_injective_iff]

/-- 有零列的矩阵的 `mulVec` 非单射（列消失版本的矩阵层引理）。 -/
theorem not_mulVec_injective_of_zero_col {K : Type*} [Field K]
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) (j : Fin n)
    (hj : ∀ i, A i j = 0) : ¬ Function.Injective A.mulVec := by
  apply not_mulVec_injective_of_not_linearIndependent
  intro hli
  exact (hli.ne_zero j) (by ext i; exact hj i)


/-- 零列给出标准基核向量：Claim 2 的矩阵层见证。 -/
theorem exists_nonzero_kernel_of_zero_col {K : Type*} [Field K]
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) (j : Fin n)
    (hj : ∀ i, A i j = 0) :
    ∃ v : Fin n → K, v ≠ 0 ∧ A.mulVec v = 0 := by
  refine ⟨Pi.single j 1, ?_, ?_⟩
  · intro h
    have h1 := congrFun h j
    simpa using h1
  · rw [Matrix.mulVec_single_one]
    ext i
    simpa [hj i]


/-- 成比例列给出具体非零核向量：Claim 3 的矩阵层见证。 -/
theorem exists_nonzero_kernel_of_col_eq_smul {K : Type*} [Field K]
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) {j l : Fin n}
    (hjl : j ≠ l) (a : K) (h : A.col j = a • A.col l) :
    ∃ v : Fin n → K, v ≠ 0 ∧ A.mulVec v = 0 := by
  refine ⟨Pi.single j 1 - a • Pi.single l 1, ?_, ?_⟩
  · intro hv
    have h1 := congrFun hv j
    simp [Pi.single_eq_same, Pi.single_eq_of_ne hjl] at h1
  · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_single_one,
      Matrix.mulVec_single_one, h, sub_eq_zero]

end Q1.Section05_FibreGeometry.Subsection02_BadSets.StratifiedClosure050202
