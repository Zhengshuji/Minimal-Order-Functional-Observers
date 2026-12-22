import Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.R01_01_01_SystemModel.Internal.Observability

/-!
# 从功能可观测性得到可行扩充

先构造指定行空间的见证，再忘掉见证得到自由行数和总行数结论。
最后单独处理固定行块满行秩的情形。旧模型暂由下方命名空间提供。
-/
namespace Q1.Observer.Existence

open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel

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
  -- 对恒等映射应用空间夹逼判据，补足缺少的维数。
  obtain ⟨R, hR⟩ := (sandwich_criterion D.L0 (1 : Matrix (Fin n) (Fin n) ℝ)).2 O hW0 hWT hdim
  have hR' : rowSpace (Matrix.fromRows D.L0 R) = O := by
    simpa [Matrix.mul_one] using hR
  have hRmat : rowSpace (Matrix.fromRows D.L0 R) =
      rowSpace (observabilityRows D.A D.C) := by
    simpa [O, observableRowSpace] using hR'
  -- 复化保持行空间等式，因而可以在复域上同时验证两个条件。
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


/-- 功能可观测时存在自由行数为 `n₀ - rank L₀` 的可行设计。 -/
theorem exists_feasibleFree_of_functionalObservable {n p r0 : ℕ}
    (D : SystemData n p r0) (hn : 1 ≤ n) (hobs : functionalObservable D) :
    FeasibleFree D (observableDim D.A D.C - D.L0.rank) := by
  classical
  obtain ⟨R, _, hA, hB⟩ := exists_validRowBlock_of_functionalObservable D hn hobs
  exact ⟨R, hA, hB⟩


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


/-- 固定行块满行秩时，可取总行数为可观测空间维数。 -/
theorem feasible_of_full_row_rank {n p r0 : ℕ}
    (D : SystemData n p r0) (hn : 1 ≤ n) (hobs : functionalObservable D)
    (hfull : D.L0.rank = r0) : Feasible D (observableDim D.A D.C) := by
  have h := exists_feasible_of_functionalObservable D hn hobs
  rwa [hfull, Nat.add_sub_cancel_left] at h

end Q1.Observer.Existence
