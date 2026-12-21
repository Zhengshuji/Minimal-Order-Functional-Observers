import Mathlib
import Q1.Section04_KroneckerDynamicProgramming.Subsection05_NonRowSlotOrder.R04_05_01_OrderSpectrum.Main

/-!
# Explicit row completion

These are the algebraic completion steps of 04.05.02 in matrix form.  Starting
from a prescribed feasible compressed space `W`, they produce explicit row
blocks `R` satisfying the requested rank guard.
-/

namespace Q1.Section04_KroneckerDynamicProgramming.Subsection05_NonRowSlotOrder.CompletionAndRecovery

open Matrix Module
open Q1.Section04_KroneckerDynamicProgramming.Subsection05_NonRowSlotOrder.OrderSpectrum
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion

/-- Full row-rank completion from an arbitrary feasible compressed space `W`. -/
theorem exists_fullRank_rows {K : Type*} [Field K] {r0 q n m : ℕ}
    (L0 : Matrix (Fin r0) (Fin n) K) (M : Matrix (Fin n) (Fin m) K)
    (W : Submodule K (Fin m → K)) (hA : rowSpace (L0 * M) ≤ W)
    (hW : W ≤ rowSpace M) (hrow : L0.rank = r0)
    (hlo : r0 + (finrank K W - finrank K (rowSpace (L0 * M))) ≤ q)
    (hhi : q ≤ finrank K W + finrank K (Matrix.vecMulLinear M).ker) :
    ∃ R : Matrix (Fin (q - r0)) (Fin n) K,
      rowSpace (Matrix.fromRows L0 R * M) = W ∧
        (Matrix.fromRows L0 R).rank = q := by
  classical
  let ρ := Matrix.vecMulLinear M
  let A := rowSpace L0
  have hmap : A.map ρ = rowSpace (L0 * M) := by
    simpa [A, ρ] using
      (Q1.Section02_EquivalentReformulation.Tools.MinimalOrder.rowSpace_mul_eq_map L0 M).symm
  have hrange : ρ.range = rowSpace M := by
    simpa [ρ] using Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion.range_eq_rowSpace M
  have hAdim : finrank K ↥A = r0 := by
    have h := (rank_eq_finrank_rowSpace L0).symm
    simpa [A, hrow] using h
  have hAr : A.map ρ ≤ W := by simpa [hmap] using hA
  have hWr : W ≤ ρ.range := by simpa [hrange] using hW
  have hq : r0 ≤ q := by omega
  have hlift : ∃ X : Submodule K (Fin n → K), A ≤ X ∧ X.map ρ = W ∧
      finrank K ↥X = q := by
    apply (exists_independent_lift_iff ρ A W hAr hWr q).mpr
    refine ⟨?_, hhi⟩
    rw [hAdim, hmap]
    exact hlo
  obtain ⟨X, hAX, hXmap, hXdim⟩ := hlift
  have hXdim' : finrank K ↥X = r0 + (q - r0) := by omega
  obtain ⟨R, hR, hrank⟩ := exists_fromRows_basis_of_le L0 X hAX hrow hXdim'
  refine ⟨R, ?_, ?_⟩
  · rw [Q1.Section02_EquivalentReformulation.Tools.MinimalOrder.rowSpace_mul_eq_map
      (Matrix.fromRows L0 R) M, hR, hXmap]
  · simpa [show r0 + (q - r0) = q by omega] using hrank

/-- Output-independent completion from an arbitrary feasible compressed space `W`. -/
theorem exists_outputIndependent_rows {K : Type*} [Field K] {r0 p q n m : ℕ}
    (Cy : Matrix (Fin p) (Fin n) K) (L0 : Matrix (Fin r0) (Fin n) K)
    (M : Matrix (Fin n) (Fin m) K) (W : Submodule K (Fin m → K))
    (hA : rowSpace (L0 * M) ≤ W) (hW : W ≤ rowSpace M)
    (hout0 : (Matrix.fromRows Cy L0).rank = p + r0)
    (hY : rowSpace Cy ≤ (Matrix.vecMulLinear M).ker)
    (hlo : r0 + (finrank K W - finrank K (rowSpace (L0 * M))) ≤ q)
    (hhi : q + p ≤ finrank K W + finrank K (Matrix.vecMulLinear M).ker) :
    ∃ R : Matrix (Fin (q - r0)) (Fin n) K,
      rowSpace (Matrix.fromRows L0 R * M) = W ∧
        (Matrix.fromRows L0 R).rank = q ∧
        (Matrix.fromRows Cy (Matrix.fromRows L0 R)).rank = p + q := by
  classical
  let ρ := Matrix.vecMulLinear M
  let A := rowSpace L0
  let Y := rowSpace Cy
  have hstack := rank_fromRows_eq_card_iff Cy L0
  simp only [Fintype.card_fin] at hstack
  obtain ⟨hCyrank, hrow, hAY⟩ := hstack.mp hout0
  have hmap : A.map ρ = rowSpace (L0 * M) := by
    simpa [A, ρ] using
      (Q1.Section02_EquivalentReformulation.Tools.MinimalOrder.rowSpace_mul_eq_map L0 M).symm
  have hrange : ρ.range = rowSpace M := by
    simpa [ρ] using Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion.range_eq_rowSpace M
  have hAdim : finrank K ↥A = r0 := by
    have h := (rank_eq_finrank_rowSpace L0).symm
    simpa [A, hrow] using h
  have hAr : A.map ρ ≤ W := by simpa [hmap] using hA
  have hWr : W ≤ ρ.range := by simpa [hrange] using hW
  have hYdim : finrank K ↥Y = p := by
    have h := (rank_eq_finrank_rowSpace Cy).symm
    simpa [Y, hCyrank] using h
  have hYker : Y ≤ LinearMap.ker ρ := by simpa [Y, ρ] using hY
  have hhi' : q + finrank K ↥Y ≤ finrank K W + finrank K (LinearMap.ker ρ) := by
    simpa [hYdim, ρ] using hhi
  have hq : r0 ≤ q := by omega
  have hlift : ∃ X : Submodule K (Fin n → K), A ≤ X ∧ X.map ρ = W ∧
      X ⊓ Y = ⊥ ∧ finrank K ↥X = q := by
    apply (output_independent_subspace_iff ρ A Y W hYker hAY hAr hWr q).mpr
    refine ⟨?_, hhi'⟩
    rw [hAdim, hmap]
    exact hlo
  obtain ⟨X, hAX, hXmap, hXY, hXdim⟩ := hlift
  have hXdim' : finrank K ↥X = r0 + (q - r0) := by omega
  obtain ⟨R, hR, hrank⟩ := exists_fromRows_basis_of_le L0 X hAX hrow hXdim'
  refine ⟨R, ?_, ?_, ?_⟩
  · rw [Q1.Section02_EquivalentReformulation.Tools.MinimalOrder.rowSpace_mul_eq_map
      (Matrix.fromRows L0 R) M, hR, hXmap]
  · simpa [show r0 + (q - r0) = q by omega] using hrank
  · have hCyStack := rank_fromRows_eq_card_iff Cy (Matrix.fromRows L0 R)
    simp only [Fintype.card_fin, Fintype.card_sum] at hCyStack
    have hLrank : (Matrix.fromRows L0 R).rank = r0 + (q - r0) := by
      simpa [show r0 + (q - r0) = q by omega] using hrank
    have hdisj : rowSpace (Matrix.fromRows L0 R) ⊓ rowSpace Cy = ⊥ := by
      rw [hR]
      simpa [Y] using hXY
    have hfinal := hCyStack.mpr ⟨hCyrank, hLrank, hdisj⟩
    simpa [show r0 + (q - r0) = q by omega] using hfinal

/-- Output-independent completion without assuming that `C` has full row rank.
Here `c = C.rank`; the condition `rank [C; L₀] = c + r₀` forces the necessary
initial row independence and disjointness. -/
theorem exists_outputIndependent_rows_rank {K : Type*} [Field K]
    {r0 p c q n m : ℕ}
    (Cy : Matrix (Fin p) (Fin n) K) (L0 : Matrix (Fin r0) (Fin n) K)
    (M : Matrix (Fin n) (Fin m) K) (W : Submodule K (Fin m → K))
    (hA : rowSpace (L0 * M) ≤ W) (hW : W ≤ rowSpace M)
    (hCyrank : Cy.rank = c)
    (hout0 : (Matrix.fromRows Cy L0).rank = c + r0)
    (hY : rowSpace Cy ≤ (Matrix.vecMulLinear M).ker)
    (hlo : r0 + (finrank K W - finrank K (rowSpace (L0 * M))) ≤ q)
    (hhi : q + c ≤ finrank K W + finrank K (Matrix.vecMulLinear M).ker) :
    ∃ R : Matrix (Fin (q - r0)) (Fin n) K,
      rowSpace (Matrix.fromRows L0 R * M) = W ∧
        (Matrix.fromRows L0 R).rank = q ∧
        (Matrix.fromRows Cy (Matrix.fromRows L0 R)).rank = c + q := by
  classical
  let ρ := Matrix.vecMulLinear M
  let A := rowSpace L0
  let Y := rowSpace Cy
  have hYdim : finrank K ↥Y = c := by
    have h := (rank_eq_finrank_rowSpace Cy).symm
    simpa [Y, hCyrank] using h
  have hArank : L0.rank = finrank K ↥A := by
    simpa [A] using rank_eq_finrank_rowSpace L0
  have hAdimle : finrank K ↥A ≤ r0 := by
    have h := Matrix.rank_le_card_height L0
    simp only [Fintype.card_fin] at h
    omega
  have hsupdim : finrank K ↥(Y ⊔ A) = c + r0 := by
    calc
      finrank K ↥(Y ⊔ A) = finrank K ↥(rowSpace (Matrix.fromRows Cy L0)) := by
        rw [rowSpace_fromRows]
      _ = (Matrix.fromRows Cy L0).rank := (rank_eq_finrank_rowSpace _).symm
      _ = c + r0 := hout0
  have hfin := Submodule.finrank_sup_add_finrank_inf_eq Y A
  rw [hsupdim, hYdim] at hfin
  have hinf0 : finrank K ↥(Y ⊓ A) = 0 := by omega
  have hAdim : finrank K ↥A = r0 := by omega
  have hAY : A ⊓ Y = ⊥ := by
    have hbot : Y ⊓ A = ⊥ := Submodule.finrank_eq_zero.mp hinf0
    simpa [inf_comm] using hbot
  have hrow : L0.rank = r0 := hArank.trans hAdim
  have hmap : A.map ρ = rowSpace (L0 * M) := by
    simpa [A, ρ] using
      (Q1.Section02_EquivalentReformulation.Tools.MinimalOrder.rowSpace_mul_eq_map L0 M).symm
  have hrange : ρ.range = rowSpace M := by
    simpa [ρ] using Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion.range_eq_rowSpace M
  have hAdim' : finrank K ↥A = r0 := hAdim
  have hAr : A.map ρ ≤ W := by simpa [hmap] using hA
  have hWr : W ≤ ρ.range := by simpa [hrange] using hW
  have hYker : Y ≤ LinearMap.ker ρ := by simpa [Y, ρ] using hY
  have hhi' : q + finrank K ↥Y ≤ finrank K W + finrank K (LinearMap.ker ρ) := by
    simpa [hYdim, ρ] using hhi
  have hq : r0 ≤ q := by omega
  have hlift : ∃ X : Submodule K (Fin n → K), A ≤ X ∧ X.map ρ = W ∧
      X ⊓ Y = ⊥ ∧ finrank K ↥X = q := by
    apply (output_independent_subspace_iff ρ A Y W hYker hAY hAr hWr q).mpr
    refine ⟨?_, hhi'⟩
    rw [hAdim', hmap]
    exact hlo
  obtain ⟨X, hAX, hXmap, hXY, hXdim⟩ := hlift
  have hXdim' : finrank K ↥X = r0 + (q - r0) := by omega
  obtain ⟨R, hR, hrank⟩ := exists_fromRows_basis_of_le L0 X hAX hrow hXdim'
  refine ⟨R, ?_, ?_, ?_⟩
  · rw [Q1.Section02_EquivalentReformulation.Tools.MinimalOrder.rowSpace_mul_eq_map
      (Matrix.fromRows L0 R) M, hR, hXmap]
  · simpa [show r0 + (q - r0) = q by omega] using hrank
  · let L := Matrix.fromRows L0 R
    have hLrow : rowSpace L = X := by simpa [L] using hR
    have houtspace : rowSpace (Matrix.fromRows Cy L) = Y ⊔ X := by
      rw [rowSpace_fromRows, hLrow]
    have hsupdim' : finrank K ↥(Y ⊔ X) = c + q := by
      rw [sup_comm, finrank_sup_of_inf_bot (by simpa [inf_comm] using hXY)]
      omega
    rw [rank_eq_finrank_rowSpace, houtspace, hsupdim']

end Q1.Section04_KroneckerDynamicProgramming.Subsection05_NonRowSlotOrder.CompletionAndRecovery
