import Architect
import Q1.Observer.Model.Main
import Q1.Observer.RowSlots.Main
import Q1.Observer.Variants.Internal.FullFree

namespace Q1.Observer.Variants

open Matrix
open Q1.LinearAlgebra.RowCore
open Q1.Observer.Model

/-- Claim 01.03.01.3：全自由模型的秩零分支 `0 ∈ Q_feas`、`q_min = 0`。 -/
@[blueprint "variants.empty"
  (title := /-- 01.03.01 §3.3 零行可行 -/)
  (statement := /-- 无固定行时，满秩模型允许零个自由行。 -/)
  (proof := /-- 空块秩为零，两条秩等式均化为相同尾块的秩。 -/)
  (hasProof := true) (latexEnv := "proposition")]
theorem fullFree_rankZero {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    FeasibleModel .full (fullFreeData A C) 0 := by
  classical
  let D := fullFreeData A C
  have hL0 : D.L0 = 0 := by
    ext i
    exact Fin.elim0 i
  have hrow : rowSpace (Matrix.fromRows D.L0 (0 : Matrix (Fin 0) (Fin n) ℝ)) =
      rowSpace (0 : Matrix (Fin 0) (Fin n) ℝ) := by
    rw [rowSpace_fromRows, hL0, rowSpace_zero]
    simp
  have hcond : ValidRows D 0 0 := by
    have h0 := rankConditions_zero D.C D.A
    have h := (rankConditions_congr_of_rowSpace_eq D.C D.A hrow).mpr h0
    simpa [ValidRows] using h
  have hrank : (Matrix.fromRows D.L0 (0 : Matrix (Fin 0) (Fin n) ℝ)).rank = 0 := by
    have hcard : Fintype.card (Fin 0 ⊕ Fin 0) = 0 := by simp
    have hle := Matrix.rank_le_card_height
      (Matrix.fromRows D.L0 (0 : Matrix (Fin 0) (Fin n) ℝ))
    have hle0 : (Matrix.fromRows D.L0 (0 : Matrix (Fin 0) (Fin n) ℝ)).rank ≤ 0 := by
      simpa [hcard] using hle
    omega
  refine ⟨0, ?_, ?_⟩
  · exact hcond
  · simpa [D, fullFreeData] using hrank

-- 01.03.01.3 · 用原定理检查独立陈述的完整类型。
example : fullFree_rankZero_statement := @fullFree_rankZero

end Q1.Observer.Variants
