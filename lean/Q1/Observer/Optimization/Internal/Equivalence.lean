import Q1.Observer.Optimization.Selection
import Q1.Observer.Model.Main
import Q1.Observer.RowSlots.Main
import Q1.Observer.Optimization.Statements

namespace Q1.Observer.Optimization

open Matrix
open Q1.Observer.Model
open Q1.LinearAlgebra.RowCore

/-- 规定行满秩时，任意可行设计的总行数不小于 `r₀`。 -/
theorem rank_ge_of_validRows {n p r0 : ℕ} (D : SystemData n p r0)
    (hrank0 : D.L0.rank = r0) {r : ℕ} {R : Matrix (Fin r) (Fin n) ℝ}
    (hR : ValidRows D r R) :
    r0 ≤ (Matrix.fromRows D.L0 R).rank := by
  classical
  have hmono : Module.finrank ℝ ↥(rowSpace D.L0) ≤
      Module.finrank ℝ ↥(rowSpace (Matrix.fromRows D.L0 R)) := by
    apply Submodule.finrank_mono
    rw [rowSpace_fromRows]
    exact le_sup_left
  have h1 : Module.finrank ℝ ↥(rowSpace D.L0) = D.L0.rank :=
    (rank_eq_finrank_rowSpace D.L0).symm
  have h2 : Module.finrank ℝ ↥(rowSpace (Matrix.fromRows D.L0 R)) =
      (Matrix.fromRows D.L0 R).rank :=
    (rank_eq_finrank_rowSpace (Matrix.fromRows D.L0 R)).symm
  rw [h1, h2] at hmono
  simpa [hrank0] using hmono

/-- 压缩引理：在 `rank L₀ = r₀` 下，任一可行设计可压缩为行数等于其秩的可行设计。 -/
theorem exists_validRows_of_rank {n p r0 : ℕ} (D : SystemData n p r0)
    (hrank0 : D.L0.rank = r0) {r : ℕ} {R : Matrix (Fin r) (Fin n) ℝ}
    (hR : ValidRows D r R) :
    ∃ R' : Matrix (Fin ((Matrix.fromRows D.L0 R).rank - r0)) (Fin n) ℝ,
      ValidRows D ((Matrix.fromRows D.L0 R).rank - r0) R' ∧
        (Matrix.fromRows D.L0 R').rank = (Matrix.fromRows D.L0 R).rank := by
  have h := select_validRows D R hR
  rw [hrank0] at h
  obtain ⟨e, he, hv⟩ := h
  refine ⟨R.submatrix e id, hv, ?_⟩
  rw [rank_eq_finrank_rowSpace, he]
  exact (rank_eq_finrank_rowSpace _).symm

end Q1.Observer.Optimization
