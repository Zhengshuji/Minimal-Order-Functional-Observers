import Q1.LinearAlgebra.RowCore.Basic
import Q1.LinearAlgebra.BasisExtraction

namespace Q1.LinearAlgebra.RowSpace

open Matrix Module
open Q1.LinearAlgebra.RowCore
open Q1.LinearAlgebra.BasisExtraction

variable {K : Type*} [Field K]

/-- 固定行空间为 U。自由行在商空间中的像恰好贡献新增的维数。 -/
private theorem quotient_dim {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (U W : Submodule K V) :
    finrank K (W.map U.mkQ) = finrank K (U ⊔ W : Submodule K V) - finrank K U := by
  let f := U.mkQ.comp W.subtype
  have h := f.finrank_range_add_finrank_ker
  have hr : LinearMap.range f = W.map U.mkQ := by
    rw [show f = U.mkQ.comp W.subtype from rfl, LinearMap.range_comp, Submodule.range_subtype]
  have hk := (Submodule.equivSubtypeMap W (LinearMap.ker f)).finrank_eq
  rw [show f = U.mkQ.comp W.subtype from rfl, LinearMap.ker_comp,
    Submodule.ker_mkQ, Submodule.map_comap_subtype, inf_comm] at hk
  rw [hr, show f = U.mkQ.comp W.subtype from rfl, LinearMap.ker_comp, Submodule.ker_mkQ, hk] at h
  have hs := Submodule.finrank_sup_add_finrank_inf_eq U W
  omega

/-- Select original rows modulo a fixed block, even if the fixed rows are dependent. -/
theorem select_rows {m r n : Type*} [Fintype m] [Fintype r] [Fintype n]
    (A : Matrix m n K) (B : Matrix r n K) :
    ∃ e : Fin ((Matrix.fromRows A B).rank - A.rank) ↪ r,
      rowSpace (Matrix.fromRows A (B.submatrix e id)) = rowSpace (Matrix.fromRows A B) := by
  classical
  let U := rowSpace A
  let v := fun i => U.mkQ (B i)
  have hd : finrank K (Submodule.span K (Set.range v)) =
      (Matrix.fromRows A B).rank - A.rank := by
    rw [rank_eq_finrank_rowSpace, rank_eq_finrank_rowSpace, rowSpace_fromRows,
      ← quotient_dim]
    exact (show finrank K ((rowSpace B).map U.mkQ) = finrank K (Submodule.span K (Set.range v)) by
      rw [rowSpace, Submodule.map_span, ← Set.range_comp]; rfl).symm
  obtain ⟨e, he, hi⟩ := exists_injective_linearIndependent v hd
  refine ⟨⟨e, he⟩, ?_⟩
  have hs : Submodule.span K (Set.range (v ∘ e)) = Submodule.span K (Set.range v) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_mono (Set.range_comp_subset_range _ _)
    · rw [finrank_span_eq_card hi, Fintype.card_fin, hd]
  have hm : (rowSpace (B.submatrix e id)).map U.mkQ = (rowSpace B).map U.mkQ := by
    simp only [rowSpace, Submodule.map_span, ← Set.range_comp]
    exact hs
  have hc := congrArg (Submodule.comap U.mkQ) hm
  rw [Submodule.comap_map_eq, Submodule.comap_map_eq, Submodule.ker_mkQ,
    sup_comm _ U, sup_comm _ U] at hc
  rw [rowSpace_fromRows, rowSpace_fromRows]
  exact hc

end Q1.LinearAlgebra.RowSpace
