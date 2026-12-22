import Q1.ControlTheory.Observability.Invariance
import Q1.Observer.Model.Internal.Feasibility

namespace Q1.Observer.Model

open Matrix
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Tools.LinearAlgebra.Subsection02_Subspaces.Sandwich
variable {K : Type*} [Field K]

export Q1.ControlTheory.Observability (obsStage_mono
  obsStage_one
  obsStage_stable_of_eq
  obsStage_stable
  obsStage_eq_iSup
  observableRowSpace_eq_iSup
  observableRowSpace_eq_obsStage
  observableRowSpace_invariant
  generator_le_observableRowSpace)

/-- 可观测行空间在三项行空间和中的饱和性：`row L = O` 时，对每个 `z`，
`row(zL-LA) ⊔ row(CA) ⊔ row(C) = O`。 -/
theorem rowSpace_pencil_sup_eq_observable {n p : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin p) (Fin n) K)
    {qType : Type*} [Fintype qType] (L : Matrix qType (Fin n) K)
    (hL : rowSpace L = observableRowSpace A C) (z : K) :
    rowSpace (z • L - L * A) ⊔ rowSpace (C * A) ⊔ rowSpace C =
      observableRowSpace A C := by
  classical
  let O := observableRowSpace A C
  have hC : rowSpace C ≤ O := generator_le_observableRowSpace hn A C
  have hA : O.map (Matrix.vecMulLinear A) ≤ O := observableRowSpace_invariant A C
  have hCA : rowSpace (C * A) ≤ O := by
    rw [rowSpace_mul_eq_map]
    exact (Submodule.map_mono hC).trans hA
  have hLmap : rowSpace (L * A) = O.map (Matrix.vecMulLinear A) := by
    rw [rowSpace_mul_eq_map, hL]
  have hPencil : rowSpace (z • L - L * A) ≤ O := by
    rw [rowSpace_pencil_eq_map, hL]
    rw [Submodule.map_le_iff_le_comap]
    intro x hx
    show (z • (LinearMap.id : (Fin n → K) →ₗ[K] (Fin n → K))
        - Matrix.vecMulLinear A) x ∈ O
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
    exact O.sub_mem (O.smul_mem z hx) (hA ⟨x, hx, rfl⟩)
  have hle : rowSpace (z • L - L * A) ⊔ rowSpace (C * A) ⊔ rowSpace C ≤ O :=
    sup_le (sup_le hPencil hCA) hC
  refine le_antisymm hle ?_
  let N := rowSpace (z • L - L * A) ⊔ rowSpace (C * A) ⊔ rowSpace C
  have hCN : rowSpace C ≤ N := le_sup_right
  have hstageN : ∀ i, i ≤ n → obsStage A C i ≤ N := by
    intro i
    induction i with
    | zero => intro _; exact bot_le
    | succ i ih =>
        intro hi
        have hstageO : obsStage A C i ≤ O := by
          have hleO := obsStage_mono A C (show i ≤ n by omega)
          rwa [← observableRowSpace_eq_obsStage] at hleO
        rw [obsStage]
        apply sup_le hCN
        rw [Submodule.map_le_iff_le_comap]
        intro x hx
        have hxN : x ∈ N := ih (by omega) hx
        have hxO : x ∈ O := hstageO hx
        have hdiff : (z • (LinearMap.id : (Fin n → K) →ₗ[K] (Fin n → K))
            - Matrix.vecMulLinear A) x ∈ rowSpace (z • L - L * A) := by
          rw [rowSpace_pencil_eq_map, hL]
          exact Submodule.mem_map.mpr ⟨x, hxO, rfl⟩
        have hdiffN : z • x - Matrix.vecMulLinear A x ∈ N := by
          have hPleN : rowSpace (z • L - L * A) ≤ N := by
            exact le_sup_left.trans le_sup_left
          have hmem : (z • (LinearMap.id : (Fin n → K) →ₗ[K] (Fin n → K))
              - Matrix.vecMulLinear A) x ∈ N := hPleN hdiff
          simpa [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] using hmem
        have hzxN : z • x ∈ N := N.smul_mem z hxN
        have hAx : Matrix.vecMulLinear A x ∈ N := by
          have hcalc : Matrix.vecMulLinear A x = z • x - (z • x - Matrix.vecMulLinear A x) := by
            abel
          rw [hcalc]
          exact N.sub_mem hzxN hdiffN
        exact hAx
  have hON : O ≤ N := by
    change observableRowSpace A C ≤ N
    rw [observableRowSpace_eq_obsStage]
    exact hstageN n le_rfl
  exact hON

/-- 若行空间等于可观测行空间，则两条秩条件成立。 -/
theorem rankConditions_of_observable {n p : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin p) (Fin n) K)
    {qType : Type*} [Fintype qType] (L : Matrix qType (Fin n) K)
    (hL : rowSpace L = observableRowSpace A C) :
    rawAlgebraic C (C * A) L (L * A) ∧ rawSpectral C (C * A) L (L * A) := by
  classical
  let O := observableRowSpace A C
  let D : Matrix (Fin p ⊕ Fin p) (Fin n) K := Matrix.fromRows (C * A) C
  have hC : rowSpace C ≤ O := generator_le_observableRowSpace hn A C
  have hA : O.map (Matrix.vecMulLinear A) ≤ O := observableRowSpace_invariant A C
  have hCA : rowSpace (C * A) ≤ O := by
    rw [rowSpace_mul_eq_map]
    exact (Submodule.map_mono hC).trans hA
  have hD : rowSpace D ≤ O := by
    rw [rowSpace_fromRows]
    exact sup_le hCA hC
  have hLA : rowSpace (L * A) ≤ O := by
    rw [rowSpace_mul_eq_map, hL]
    exact hA
  constructor
  · unfold rawAlgebraic
    rw [rawAlgebraic_iff_rowSpace L A D]
    have hR : rowSpace L ⊔ rowSpace D = O := by
      rw [hL, sup_eq_left.mpr hD]
    rw [hR]
    exact hLA
  · intro z
    have hN := rowSpace_pencil_sup_eq_observable hn A C L hL z
    have hDsup : rowSpace (Matrix.fromRows (C * A) C) = rowSpace (C * A) ⊔ rowSpace C :=
      rowSpace_fromRows (C * A) C
    have hrow1 : rowSpace (Matrix.fromRows (z • L - L * A) D) = O := by
      rw [rowSpace_fromRows, hDsup, ← sup_assoc, hN]
    have hrow2 : rowSpace (Matrix.fromRows L D) = O := by
      rw [rowSpace_fromRows, hDsup, ← sup_assoc, hL]
      rw [sup_eq_left.mpr hCA, sup_eq_left.mpr hC]
    have hEq : rowSpace (Matrix.fromRows (z • L - L * A) D) =
        rowSpace (Matrix.fromRows L D) := by rw [hrow1, hrow2]
    rw [rank_eq_finrank_rowSpace, rank_eq_finrank_rowSpace, hEq]

end Q1.Observer.Model
