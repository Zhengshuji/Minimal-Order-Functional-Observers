import Architect
import Q1.LinearAlgebra.RowSpace.Selection
import Q1.Observer.Model.Internal.Feasibility
import Q1.Observer.Optimization.Statements

namespace Q1.Observer.Optimization

open Matrix Q1.Observer.Model Q1.LinearAlgebra.RowSpace
open Q1.LinearAlgebra.RowCore

/-- R3. 只在把行空间等式转为可行性时使用观测器条件。 -/
@[blueprint "slot.select"
  (title := /-- 01.02.02 §3.7 按秩增量选取原自由行 -/)
  (statement := /-- 若 $R$ 有效，令 $d=\operatorname{rank}[L_0;R]-\operatorname{rank}L_0$。存在从 $d$ 个下标到原自由行下标的单射，取出的行保持堆叠行空间和有效性。 -/)
  (proof := /-- 在模去固定行空间的商空间中从原自由行的像选基，沿下标取回代表元，再用行空间替换。零维时取空族。 -/)
  (hasProof := true) (latexEnv := "proposition")]
theorem select_validRows {n p r0 r : ℕ} (D : SystemData n p r0)
    (R : Matrix (Fin r) (Fin n) ℝ) (hR : ValidRows D r R) :
    let d := (Matrix.fromRows D.L0 R).rank - D.L0.rank
    ∃ e : Fin d ↪ Fin r,
      rowSpace (Matrix.fromRows D.L0 (R.submatrix e id)) = rowSpace (Matrix.fromRows D.L0 R) ∧
      ValidRows D d (R.submatrix e id) := by
  obtain ⟨e, he⟩ := select_rows D.L0 R
  exact ⟨e, he, (rankConditions_congr_of_rowSpace_eq D.C D.A he).mpr hR⟩

end Q1.Observer.Optimization
