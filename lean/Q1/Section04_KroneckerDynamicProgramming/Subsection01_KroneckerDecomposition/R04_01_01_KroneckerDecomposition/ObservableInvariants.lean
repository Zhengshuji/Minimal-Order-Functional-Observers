import Q1.Section04_KroneckerDynamicProgramming.Subsection01_KroneckerDecomposition.R04_01_01_KroneckerDecomposition.Observable

/-!
# Observable filtration invariants

This file records the dimension sequence `ρ_j = dim O_j` and its increments
`d_j = ρ_j - ρ_{j-1}`, together with the kernel-dimension identity for the
matrix row-pair map.
-/

namespace Q1.Section04_KroneckerDynamicProgramming.Subsection01_KroneckerDecomposition.KroneckerDecomposition

open Module Matrix

variable {K : Type*} [Field K]

/-- Dimension of the `j`-th observable filtration stage. -/
noncomputable def observableRank {E : Type*} [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] (A : E →ₗ[K] E) (C : Submodule K E) (j : ℕ) : ℕ :=
  finrank K (observableStage A C j)

/-- Successive increment of the observable filtration dimension. -/
noncomputable def observableIncrement {E : Type*} [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] (A : E →ₗ[K] E) (C : Submodule K E) (j : ℕ) : ℕ :=
  observableRank A C j - observableRank A C (j - 1)

/-- Rank-nullity for the matrix row-pair map, written with `kappa`. -/
theorem matrixObservablePairs_finrank_add_kappa {p n k : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (Cy : Matrix (Fin p) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K)
    (hN : N.mulVecLin.range = (Matrix.fromRows (Cy * A) Cy).mulVecLin.ker) :
    finrank K ↥(matrixObservablePairs A Cy N) +
        kappa (observablePair (Matrix.vecMulLinear A) (Matrix.vecMulLinear N)) =
      finrank K ↥(matrixObservable A Cy) := by
  unfold kappa
  exact matrixObservablePairs_finrank_add_ker A Cy N hN

/-- The common kernel dimension of the row-pair map equals
`dim O - dim W_max`. -/
theorem kappa_matrixObservablePairs_eq {p n k : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (Cy : Matrix (Fin p) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K)
    (hN : N.mulVecLin.range = (Matrix.fromRows (Cy * A) Cy).mulVecLin.ker) :
    kappa (observablePair (Matrix.vecMulLinear A) (Matrix.vecMulLinear N)) =
      finrank K ↥(matrixObservable A Cy) -
        finrank K ↥(matrixObservablePairs A Cy N) := by
  unfold kappa
  have h := matrixObservablePairs_finrank_add_ker A Cy N hN
  omega

end Q1.Section04_KroneckerDynamicProgramming.Subsection01_KroneckerDecomposition.KroneckerDecomposition
