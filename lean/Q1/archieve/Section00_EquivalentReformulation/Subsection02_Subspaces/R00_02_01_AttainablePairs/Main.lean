import Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.R00_02_01_AttainablePairs.Auxiliary
import Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.R00_02_01_AttainablePairs.MatrixBridge
import Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.R00_02_01_AttainablePairs.BasisChange

/-!
Formalization of the Main Theorem of 00.02.01: attainable row pairs and the coordinate count.
-/

namespace Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.AttainablePairs

open Module LinearMap

variable {K E F : Type*} [Field K]
  [AddCommGroup E] [Module K E] [FiniteDimensional K E]
  [AddCommGroup F] [Module K F] [FiniteDimensional K F]

/-- [Proposition] **Proposition 3（可达行对与有效维数）**。设 `f` 满射（`N` 列满秩，`f x = x N`），则

1. `kappa_obs = r · d₀`，其中 `d₀ = finrank (freePairSpace f g)`；
2. `y` 属于自由行对空间当且仅当它是某个 `x` 的像 `(f x, g x)`；
3. `finrank F ≤ d₀`（即 `k ≤ d₀`）；
4. `r ≥ 1` 时 `d₀ ≤ kappa_obs`。
-/
theorem attainable_pairs (r : ℕ) (f g : E →ₗ[K] F) (hf : Function.Surjective f) :
    kappaObs r f g = r * finrank K (freePairSpace f g) ∧
    (∀ y : F × F, y ∈ freePairSpace f g ↔ ∃ x : E, (f x, g x) = y) ∧
    finrank K F ≤ finrank K (freePairSpace f g) ∧
    (1 ≤ r → finrank K (freePairSpace f g) ≤ kappaObs r f g) := by
  refine ⟨kappaObs_eq_mul_freePairSpace r f g, ?_,
    finrank_le_freePairSpace_of_surjective f g hf, ?_⟩
  · intro y
    exact mem_freePairSpace_iff f g y
  · intro hr
    rw [kappaObs_eq_mul_freePairSpace]
    exact Nat.le_mul_of_pos_left _ hr


/-- 可达行对空间的有限维基坐标。 -/
noncomputable def pairCoordinates (f g : E →ₗ[K] F) :
    freePairSpace f g ≃ₗ[K] (Fin (finrank K (freePairSpace f g)) → K) :=
  (Module.finBasis K (freePairSpace f g)).equivFun

theorem unique_pair_coordinates (f g : E →ₗ[K] F) (z : freePairSpace f g) :
    ∃! c, (pairCoordinates f g).symm c = z := by
  refine ⟨pairCoordinates f g z, (pairCoordinates f g).symm_apply_apply z, ?_⟩
  intro c hc
  rw [← hc, LinearEquiv.apply_symm_apply]

/-- **Proposition 3（矩阵版）**：取 `f = rowMul N`、`g = rowMul (A*N)`，把 `attainable_pairs`
翻译成行对矩阵 `T = row[N AN]` 的行空间陈述。 -/
theorem attainable_pairs_matrix (r : ℕ) (N : Matrix (Fin n) (Fin k) K)
    (A : Matrix (Fin n) (Fin n) K) (hN : Function.Surjective (rowMul N)) :
    kappaObs r (rowMul N) (rowMul (A * N))
        = r * finrank K (Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion.rowSpace (rowPairMatrix N A)) ∧
    finrank K (Fin k → K)
        ≤ finrank K (Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion.rowSpace (rowPairMatrix N A)) ∧
    (1 ≤ r → finrank K (Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion.rowSpace (rowPairMatrix N A))
        ≤ kappaObs r (rowMul N) (rowMul (A * N))) := by
  have hdim0 : finrank K (freePairSpace (N.transpose.mulVecLin) ((A * N).transpose.mulVecLin))
      = finrank K (Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion.rowSpace (rowPairMatrix N A)) := by
    rw [freePairSpace_eq_map_rowPairSpace]
    exact LinearEquiv.finrank_map_eq _ _
  have hdim : finrank K (freePairSpace (rowMul N) (rowMul (A * N)))
      = finrank K (Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion.rowSpace (rowPairMatrix N A)) := hdim0
  have h := attainable_pairs r (rowMul N) (rowMul (A * N)) hN
  refine ⟨?_, ?_, ?_⟩
  · rw [h.1, hdim]
  · simpa [hdim] using h.2.2.1
  · intro hr
    rw [← hdim]
    exact h.2.2.2 hr

/-- [Corollary 1] 维数界：`f` 满射时 `dim F ≤ d₀ ≤ 2 · dim F`，且 `r ≥ 1` 时 `d₀ ≤ κ_obs`。 -/
theorem dimension_bounds (r : ℕ) (f g : E →ₗ[K] F) (hf : Function.Surjective f) :
    finrank K F ≤ finrank K (freePairSpace f g) ∧
    finrank K (freePairSpace f g) ≤ 2 * finrank K F ∧
    (1 ≤ r → finrank K (freePairSpace f g) ≤ kappaObs r f g) :=
  ⟨finrank_le_freePairSpace_of_surjective f g hf,
    finrank_freePairSpace_le_two_mul f g,
    fun hr => (attainable_pairs r f g hf).2.2.2 hr⟩

end Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.AttainablePairs
