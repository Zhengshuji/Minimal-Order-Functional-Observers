import Q1.Section02_EquivalentReformulation.Tools.Observable
import Q1.Section02_EquivalentReformulation.Tools.PairBridge
import Q1.Tools.RowSpace

/-! 02.03.03：最大可行空间与全局存在性的 Section 02 接口。

通用观测工具位于 `Section02_EquivalentReformulation.Tools.Observable`。
-/

namespace Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.MaxFeasibleSpace

open Module Matrix
open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion
open Q1.Section00_EquivalentReformulation.Subsection03_Projections.RowSpaceForm
open Q1.Section02_EquivalentReformulation.Tools.Observable

variable {K : Type*} [Field K]

/-- 02.03.03.1：有限观测滤过 `O_j`（矩阵形式）。 -/
def observableFilter {p n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (C : Matrix (Fin p) (Fin n) K) (j : ℕ) : Submodule K (Fin n → K) :=
  observableStage (Matrix.vecMulLinear A) (rowSpace C) j

/-- 02.03.03.2：核与原像的通用引理。 -/
theorem comap_map_observable {E V : Type*} [AddCommGroup E] [Module K E]
    [AddCommGroup V] [Module K V] (ρ : E →ₗ[K] V) (O : Submodule K E)
    (hker : LinearMap.ker ρ ≤ O) : (O.map ρ).comap ρ = O :=
  Q1.Section02_EquivalentReformulation.Tools.Observable.comap_map_observable
    ρ O hker

/-- 02.03.03.3：最大可行行空间候选。 -/
def maxFeasiblePairSpace {p n k : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (C : Matrix (Fin p) (Fin n) K) (N : Matrix (Fin n) (Fin k) K) :
    Submodule K ((Fin k → K) × (Fin k → K)) :=
  matrixObservablePairs A C N

/-- 02.03.03.3：最大候选的可行性。 -/
theorem maxFeasiblePairSpace_feasible {p n k : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin p) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K)
    (hN : N.mulVecLin.range = (Matrix.fromRows (C * A) C).mulVecLin.ker) :
    pi2 (maxFeasiblePairSpace A C N) ≤ pi1 (maxFeasiblePairSpace A C N) ∧
      ∀ lam : K,
        piLam lam (maxFeasiblePairSpace A C N) = pi1 (maxFeasiblePairSpace A C N) :=
  matrixObservablePairs_feasible A C N hN

/-- 02.03.03.4：`W_max` 等于观测滤过（按 `i < n` 的有限块写成）的像。 -/
theorem maxFeasiblePairSpace_eq_rho_observable {p n k : ℕ} [IsAlgClosed K]
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin p) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K) :
    maxFeasiblePairSpace A C N =
      (⨆ i : Fin n, rowSpace (C * A ^ (i : ℕ))).map
        (observablePair (Matrix.vecMulLinear A) (Matrix.vecMulLinear N)) := by
  unfold maxFeasiblePairSpace matrixObservablePairs
  rw [matrixObservable_eq_finite_rowSpan]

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

/-- 02.03.03.2：最大候选在 `ρ` 下的原像就是完整观测空间。 -/
theorem maxFeasiblePairSpace_preimage {p n k : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin p) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K)
    (hN : N.mulVecLin.range = (Matrix.fromRows (C * A) C).mulVecLin.ker) :
    (maxFeasiblePairSpace A C N).comap
      (observablePair (Matrix.vecMulLinear A) (Matrix.vecMulLinear N)) =
        matrixObservable A C :=
  matrixObservablePairs_preimage A C N hN

/-- 02.03.03.1：二阶观测滤过等于 `row [C A; C]`。 -/
theorem observableFilter_two_eq_rowSpace {p n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin p) (Fin n) K) :
    observableFilter A C 2 = rowSpace (Matrix.fromRows (C * A) C) := by
  rw [observableFilter, observableStage]
  simp [observableStage, rowSpace_fromRows,
    Q1.Section03_ParametricComplexity.Subsection00_FeasibleOrderLegacy.MinimalOrderTheorem.rowSpace_mul_eq_map,
    sup_comm]

/-- 02.03.03.2：`ker ρ ⊆ O₂`。 -/
theorem observablePair_ker_le_filter {p n k : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin p) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K)
    (hN : N.mulVecLin.range = (Matrix.fromRows (C * A) C).mulVecLin.ker) :
    (observablePair (Matrix.vecMulLinear A) (Matrix.vecMulLinear N)).ker ≤
      observableFilter A C 2 := by
  intro x hx
  have hfst : Matrix.vecMulLinear N x = 0 := by
    have h := congrArg Prod.fst (LinearMap.mem_ker.mp hx)
    simpa [observablePair] using h
  have hker : x ∈ (Matrix.vecMulLinear N).ker := hfst
  rw [ker_rowCompression_eq_rowSpace _ N hN] at hker
  rw [observableFilter_two_eq_rowSpace A C]
  exact hker

/-- 02.03.03.2：`O₂ ⊆ O`。 -/
theorem observableFilter_two_le_observable {p n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin p) (Fin n) K) :
    observableFilter A C 2 ≤ matrixObservable A C :=
  observableStage_le (Matrix.vecMulLinear A) (rowSpace C) 2

/-- 最大可行行对空间包含于目标行对空间 `T_pair`。 -/
theorem maxFeasiblePairSpace_le_targetPairSpace {p n k : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin p) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K) :
    maxFeasiblePairSpace A C N ≤
      Q1.Section00_EquivalentReformulation.Subsection03_Projections.RowSpaceForm.pairRowSpace N (A * N) := by
  let ρ := observablePair (Matrix.vecMulLinear A) (Matrix.vecMulLinear N)
  have hrow : rowSpace (1 : Matrix (Fin n) (Fin n) K) = ⊤ := by
    rw [Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.AttainablePairs.rowSpace_eq_range_transpose_mulVecLin,
      Matrix.transpose_one, Matrix.mulVecLin_one, LinearMap.range_id]
  have htop : Q1.Section00_EquivalentReformulation.Subsection03_Projections.RowSpaceForm.pairRowSpace N (A * N) =
      (⊤ : Submodule K (Fin n → K)).map ρ := by
    rw [← hrow]
    simpa [ρ, one_mul] using (pairRowSpace_eq_observablePair_map (K := K)
      (1 : Matrix (Fin n) (Fin n) K) A N)
  rw [htop]
  unfold maxFeasiblePairSpace matrixObservablePairs
  exact Submodule.map_mono le_top

end Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.MaxFeasibleSpace
