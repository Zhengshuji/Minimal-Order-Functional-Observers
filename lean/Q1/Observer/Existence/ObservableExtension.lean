import Q1.LinearAlgebra.RowSpace.Selection
import Q1.Observer.Model.Internal.Observability

/-!
# 从功能可观测性得到可行扩充

先构造指定行空间的见证，再忘掉见证得到自由行数和总行数结论。
最后单独处理固定行块满行秩的情形。
-/
namespace Q1.Observer.Existence

open Q1.Observer.Model

open Matrix
open Q1.LinearAlgebra.RowCore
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
  let B := observabilityRows D.A D.C
  have hs : rowSpace (Matrix.fromRows D.L0 B) = O := by
    rw [rowSpace_fromRows]
    exact sup_eq_right.mpr hobs
  have hr : (Matrix.fromRows D.L0 B).rank = observableDim D.A D.C := by
    rw [rank_eq_finrank_rowSpace, hs]
    rfl
  -- 在模掉固定行空间的商空间中，从可观测矩阵的原行中选基。
  have pick := Q1.LinearAlgebra.RowSpace.select_rows D.L0 B
  rw [hr, hs] at pick
  obtain ⟨e, he⟩ := pick
  let R := B.submatrix e id
  have hR' : rowSpace (Matrix.fromRows D.L0 R) = O := he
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
