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

end Q1.Section05_FibreGeometry.Subsection02_BadSets.StratifiedClosure050202
