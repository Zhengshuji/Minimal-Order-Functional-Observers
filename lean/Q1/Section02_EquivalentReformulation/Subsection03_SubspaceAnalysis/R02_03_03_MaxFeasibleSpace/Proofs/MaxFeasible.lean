import Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.R02_03_03_MaxFeasibleSpace.Statements
import Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.R02_03_03_MaxFeasibleSpace.Internal.Auxiliary

/-! R02_03_03_MaxFeasibleSpace 的正文证明（MaxFeasible）。 -/

namespace Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.MaxFeasibleSpace

open Module Matrix
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm
open Q1.Section02_EquivalentReformulation.Tools.Observable
variable {K : Type*} [Field K]

/-- 02.03.03.2：核与原像的通用引理。 -/
theorem comap_map_observable {E V : Type*} [AddCommGroup E] [Module K E]
    [AddCommGroup V] [Module K V] (ρ : E →ₗ[K] V) (O : Submodule K E)
    (hker : LinearMap.ker ρ ≤ O) : (O.map ρ).comap ρ = O :=
  Q1.Section02_EquivalentReformulation.Tools.Observable.comap_map_observable
    ρ O hker

example : comap_map_observable_statement := @comap_map_observable

/-- 02.03.03.4：任意可行行对空间都包含在最大候选内。 -/
theorem maximal_feasible_space {I : Type*} [Fintype I] {p n k : ℕ} [IsAlgClosed K]
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin p) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K)
    (hN : N.mulVecLin.range = (Matrix.fromRows (C * A) C).mulVecLin.ker)
    (L : Matrix I (Fin n) K)
    (hle : rowSpace (L * (A * N)) ≤ rowSpace (L * N))
    (hspec : ∀ lam : K, (lam • (L * N) - L * (A * N)).rank = (L * N).rank) :
    pairRowSpace (L * N) (L * (A * N)) ≤ maxFeasiblePairSpace A C N :=
  le_matrixObservablePairs_of_spectral A C N hN L hle hspec

example : maximal_feasible_space_statement := @maximal_feasible_space

/-- 02.03.03.5：`W_0 ≤ W_max` 等价于 `row L_0` 落在观测空间中。 -/
theorem fixedRows_le_maxFeasible_iff {I : Type*} [Fintype I] {p n k : ℕ} [IsAlgClosed K]
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin p) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K)
    (hN : N.mulVecLin.range = (Matrix.fromRows (C * A) C).mulVecLin.ker)
    (L0 : Matrix I (Fin n) K) :
    pairRowSpace (L0 * N) (L0 * (A * N)) ≤ maxFeasiblePairSpace A C N ↔
      rowSpace L0 ≤ matrixObservable A C := by
  let ρ := observablePair (Matrix.vecMulLinear A) (Matrix.vecMulLinear N)
  have hpre : (matrixObservablePairs A C N).comap ρ = matrixObservable A C :=
    matrixObservablePairs_preimage A C N hN
  have hW0 : pairRowSpace (L0 * N) (L0 * (A * N)) = (rowSpace L0).map ρ :=
    pairRowSpace_eq_observablePair_map L0 A N
  constructor
  · intro h
    rw [hW0] at h
    have h' : rowSpace L0 ≤ (maxFeasiblePairSpace A C N).comap ρ :=
      (Submodule.map_le_iff_le_comap).mp h
    simpa [maxFeasiblePairSpace, hpre] using h'
  · intro h
    rw [hW0]
    exact Submodule.map_mono h

example : fixedRows_le_maxFeasible_iff_statement := @fixedRows_le_maxFeasible_iff

end Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.MaxFeasibleSpace
