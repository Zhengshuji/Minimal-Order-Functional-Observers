import Q1.Observer.Existence.ObservableExtension
namespace Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel

open Matrix
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Tools.LinearAlgebra.Subsection02_Subspaces.Sandwich
variable {K : Type*} [Field K]

-- 保留原有全名与独立规格检查。
/-- 功能可观测时，存在一个可观测行空间等于 `O_C` 的可行设计，且总行数为
`r₀ + n₀ - rank L₀`。 -/
theorem exists_validRowBlock_of_functionalObservable {n p r0 : ℕ}
    (D : SystemData n p r0) (hn : 1 ≤ n) (hobs : functionalObservable D) :
    ∃ R : Matrix (Fin (observableDim D.A D.C - D.L0.rank)) (Fin n) ℝ,
      rowSpace (Matrix.fromRows D.L0 R) = observableRowSpace D.A D.C ∧
        rankConditionA D.C D.A (Matrix.fromRows D.L0 R) ∧
          rankConditionB D.C D.A (Matrix.fromRows D.L0 R) :=
  Q1.Observer.Existence.exists_validRowBlock_of_functionalObservable D hn hobs

-- 01.01.01.7 · 用原定理检查独立陈述的完整类型。
example : exists_validRowBlock_of_functionalObservable_statement := @exists_validRowBlock_of_functionalObservable

/-- 功能可观测时存在自由行数为 `n₀ - rank L₀` 的可行设计。 -/
theorem exists_feasibleFree_of_functionalObservable {n p r0 : ℕ}
    (D : SystemData n p r0) (hn : 1 ≤ n) (hobs : functionalObservable D) :
    FeasibleFree D (observableDim D.A D.C - D.L0.rank) :=
  Q1.Observer.Existence.exists_feasibleFree_of_functionalObservable D hn hobs

-- 01.01.01.7 · 用原定理检查独立陈述的完整类型。
example : exists_feasibleFree_of_functionalObservable_statement := @exists_feasibleFree_of_functionalObservable

/-- 功能可观测性的全局行数上界：存在行数为 `r₀ + n₀ - rank L₀` 的可行设计。 -/
theorem exists_feasible_of_functionalObservable {n p r0 : ℕ}
    (D : SystemData n p r0) (hn : 1 ≤ n) (hobs : functionalObservable D) :
    Feasible D (r0 + observableDim D.A D.C - D.L0.rank) :=
  Q1.Observer.Existence.exists_feasible_of_functionalObservable D hn hobs

-- 01.01.01.7 · 用原定理检查独立陈述的完整类型。
example : exists_feasible_of_functionalObservable_statement := @exists_feasible_of_functionalObservable

/-- Claim 01.01.01.8：观测器阶不超过总行数。 -/
theorem ord_le_rowCount {q n : ℕ} (L : Matrix (Fin q) (Fin n) ℝ) : ord L ≤ q := by
  rw [ord]
  simpa using Matrix.rank_le_card_height L

-- 01.01.01.8 · 用原定理检查独立陈述的完整类型。
example : ord_le_rowCount_statement := @ord_le_rowCount

/-- 阶等于行数当且仅当行满秩。 -/
theorem ord_eq_rowCount_iff {q n : ℕ} (L : Matrix (Fin q) (Fin n) ℝ) :
    ord L = q ↔ L.rank = q := Iff.rfl

-- 01.01.01.8 · 用原定理检查独立陈述的完整类型。
example : ord_eq_rowCount_iff_statement := @ord_eq_rowCount_iff

end Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel
