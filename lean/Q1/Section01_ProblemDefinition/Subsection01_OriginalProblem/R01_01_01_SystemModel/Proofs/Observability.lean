import Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.R01_01_01_SystemModel.Internal.Observability

namespace Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel

open Matrix
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Tools.LinearAlgebra.Subsection02_Subspaces.Sandwich
variable {K : Type*} [Field K]

/-- 功能可观测时，存在一个可观测行空间等于 `O_C` 的可行设计，且总行数为
`r₀ + n₀ - rank L₀`。 -/
theorem exists_validRowBlock_of_functionalObservable {n p r0 : ℕ}
    (D : SystemData n p r0) (hn : 1 ≤ n) (hobs : functionalObservable D) :
    ∃ R : Matrix (Fin (observableDim D.A D.C - D.L0.rank)) (Fin n) ℝ,
      rowSpace (Matrix.fromRows D.L0 R) = observableRowSpace D.A D.C ∧
        rankConditionA D.C D.A (Matrix.fromRows D.L0 R) ∧
          rankConditionB D.C D.A (Matrix.fromRows D.L0 R) := by
  classical
  let O := observableRowSpace D.A D.C
  let n0 := observableDim D.A D.C
  let r := n0 - D.L0.rank
  have hobs' : rowSpace D.L0 ≤ observableRowSpace D.A D.C := by
    simpa [functionalObservable] using hobs
  have hW0 : rowSpace (D.L0 * (1 : Matrix (Fin n) (Fin n) ℝ)) ≤ O := by
    simpa [Matrix.mul_one] using hobs'
  have hone : rowSpace (1 : Matrix (Fin n) (Fin n) ℝ) = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_eq le_top
    rw [← rank_eq_finrank_rowSpace, Matrix.rank_one, finrank_top]
    simp [Module.finrank_pi_fintype]
  have hWT : O ≤ rowSpace (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [hone]
    exact le_top
  have hle : D.L0.rank ≤ observableDim D.A D.C := by
    have h := Submodule.finrank_mono hobs'
    simpa [observableDim, rank_eq_finrank_rowSpace] using h
  have hdim : Module.finrank ℝ ↥O
      ≤ Module.finrank ℝ ↥(rowSpace (D.L0 * (1 : Matrix (Fin n) (Fin n) ℝ))) + r := by
    rw [Matrix.mul_one]
    rw [← rank_eq_finrank_rowSpace]
    dsimp [O, n0, r, observableDim]
    omega
  obtain ⟨R, hR⟩ := (sandwich_criterion D.L0 (1 : Matrix (Fin n) (Fin n) ℝ)).2 O hW0 hWT hdim
  have hR' : rowSpace (Matrix.fromRows D.L0 R) = O := by
    simpa [Matrix.mul_one] using hR
  have hRmat : rowSpace (Matrix.fromRows D.L0 R) =
      rowSpace (observabilityRows D.A D.C) := by
    simpa [O, observableRowSpace] using hR'
  have hcomplexRow : rowSpace (complexify (Matrix.fromRows D.L0 R)) =
      observableRowSpace (complexify D.A) (complexify D.C) := by
    calc
      rowSpace (complexify (Matrix.fromRows D.L0 R))
          = rowSpace (complexify (observabilityRows D.A D.C)) :=
              rowSpace_complexify_eq_of_rowSpace_eq hRmat
      _ = rowSpace (observabilityRows (complexify D.A) (complexify D.C)) := by
              rw [complexify_observabilityRows]
      _ = observableRowSpace (complexify D.A) (complexify D.C) := rfl
  have hconds := rankConditions_of_observable (K := ℂ) hn
    (complexify D.A) (complexify D.C) (complexify (Matrix.fromRows D.L0 R)) hcomplexRow
  refine ⟨R, hR', ?_, ?_⟩
  · exact (rankConditionA_iff_complex D.C D.A (Matrix.fromRows D.L0 R)).mpr hconds.1
  · exact (rankConditionB_iff_complex D.C D.A (Matrix.fromRows D.L0 R)).mpr hconds.2

-- 01.01.01.7 · 用原定理检查独立陈述的完整类型。
example : exists_validRowBlock_of_functionalObservable_statement := @exists_validRowBlock_of_functionalObservable

/-- 功能可观测时存在自由行数为 `n₀ - rank L₀` 的可行设计。 -/
theorem exists_feasibleFree_of_functionalObservable {n p r0 : ℕ}
    (D : SystemData n p r0) (hn : 1 ≤ n) (hobs : functionalObservable D) :
    FeasibleFree D (observableDim D.A D.C - D.L0.rank) := by
  classical
  obtain ⟨R, _, hA, hB⟩ := exists_validRowBlock_of_functionalObservable D hn hobs
  exact ⟨R, hA, hB⟩

-- 01.01.01.7 · 用原定理检查独立陈述的完整类型。
example : exists_feasibleFree_of_functionalObservable_statement := @exists_feasibleFree_of_functionalObservable

/-- 功能可观测性的全局行数上界：存在行数为 `r₀ + n₀ - rank L₀` 的可行设计。 -/
theorem exists_feasible_of_functionalObservable {n p r0 : ℕ}
    (D : SystemData n p r0) (hn : 1 ≤ n) (hobs : functionalObservable D) :
    Feasible D (r0 + observableDim D.A D.C - D.L0.rank) := by
  classical
  have hle : D.L0.rank ≤ observableDim D.A D.C := by
    have h := Submodule.finrank_mono hobs
    simpa [observableDim, rank_eq_finrank_rowSpace] using h
  refine ⟨by omega, ?_⟩
  rw [show r0 + observableDim D.A D.C - D.L0.rank - r0 =
      observableDim D.A D.C - D.L0.rank by omega]
  exact exists_feasibleFree_of_functionalObservable D hn hobs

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
