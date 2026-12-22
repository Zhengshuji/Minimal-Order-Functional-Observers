import Q1.Tools.LinearAlgebra.BasisExtraction
import Mathlib

/-! 通用工具：从秩界提取非零子式，以及一元多项式矩阵的有限秩亏频率。 -/

namespace Q1.Section04_KroneckerDynamicProgramming.Tools.RankDrop

open Q1.Tools.LinearAlgebra.ZeroFreeRows

variable {F : Type} [Field F]

/-- A rank bound produces a minor of the requested order with nonzero
determinant. Both index lists are injective. -/
theorem exists_minor_ne_zero_of_le_rank {F : Type} [Field F] {m n r : ℕ}
    (M : Matrix (Fin m) (Fin n) F) (hr : r ≤ M.rank) :
    ∃ i : Fin r → Fin m, Function.Injective i ∧
      ∃ j : Fin r → Fin n, Function.Injective j ∧ (M.submatrix i j).det ≠ 0 := by
  classical
  obtain ⟨j₀, hj₀, hLI₀⟩ :=
    exists_injective_linearIndependent M.col M.rank_eq_finrank_span_cols.symm
  let j : Fin r → Fin n := j₀ ∘ Fin.castLE hr
  have hj : Function.Injective j := hj₀.comp (Fin.castLE_injective hr)
  have hLI : LinearIndependent F ((M.submatrix id j).col) := by
    exact hLI₀.comp (Fin.castLE hr) (Fin.castLE_injective hr)
  have hM : (M.submatrix id j).rank = r := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hLI, Fintype.card_fin]
  obtain ⟨i, hi, hdet⟩ := exists_invertible_cols (M.submatrix id j).transpose
    (by rw [Matrix.rank_transpose, hM])
  refine ⟨i, hi, j, hj, ?_⟩
  rw [← Matrix.det_transpose]
  exact hdet

/-- Outside finitely many roots, a univariate polynomial matrix has rank at
least any rank attained at a single frequency. -/
theorem finite_low_rank_frequencies {F : Type} [Field F] {m n r : ℕ}
    (M : Matrix (Fin m) (Fin n) (Polynomial F))
    (hgood : ∃ x, r ≤ (M.map (Polynomial.eval x)).rank) :
    {x : F | (M.map (Polynomial.eval x)).rank < r}.Finite := by
  classical
  obtain ⟨x, hx⟩ := hgood
  obtain ⟨i, _, j, _, hdet⟩ := exists_minor_ne_zero_of_le_rank (M.map (Polynomial.eval x)) hx
  let p := (M.submatrix i j).det
  have heval (t : F) : p.eval t = ((M.map (Polynomial.eval t)).submatrix i j).det :=
    RingHom.map_det (Polynomial.evalRingHom t) _
  have hp : p ≠ 0 := by
    intro hp
    apply hdet
    rw [← heval, hp, Polynomial.eval_zero]
  apply (Polynomial.finite_setOfPred_isRoot hp).subset
  intro t ht
  change p.eval t = 0
  rw [heval]
  by_contra hn
  have hfull : ((M.map (Polynomial.eval t)).submatrix i j).rank = r := by
    rw [Matrix.rank_eq_finrank_span_cols,
      finrank_span_eq_card (Matrix.linearIndependent_cols_of_det_ne_zero hn), Fintype.card_fin]
  have hle := Matrix.rank_submatrix_le (M.map (Polynomial.eval t)) i j
  rw [hfull] at hle
  exact (Nat.not_lt_of_ge hle) ht

end Q1.Section04_KroneckerDynamicProgramming.Tools.RankDrop
