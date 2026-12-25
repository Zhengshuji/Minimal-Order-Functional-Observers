import Architect
import Q1.Observer.Subspace.Statements
import Q1.ControlTheory.Observability.Maximal
import Q1.LinearAlgebra.RowSpace.Actions

/-!
# 02.03.03 最大可行空间：证明

把旧归档的 `Observable` 最大性工具移植到新的可观测性/行对路径后，
`matrixObservablePairs` 就是观测空间在行对映射下的像。本文件完成：
核与二阶滤过、原像识别、任意压缩行对空间的上界，以及固定行块包含检验。
-/

namespace Q1.Observer.Subspace

open Module Matrix
open Q1.LinearAlgebra.RowPair
open Q1.LinearAlgebra.RowCore
open Q1.LinearAlgebra.RowSpace
open Q1.ControlTheory.Observability.Maximal

variable {K : Type*} [Field K]

/-- 二阶观测滤过正好是 `row [C A; C]`。 -/
theorem observableFilter_two_eq_rowSpace {p n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin p) (Fin n) K) :
    observableFilter A C 2 = rowSpace (Matrix.fromRows (C * A) C) := by
  rw [observableFilter, observableStage]
  simp [observableStage, rowSpace_fromRows, rowSpace_mul_eq_map, sup_comm]

/-- 02.03.03 §3.2：公共行对映射的核、二阶滤过与原像。 -/
@[blueprint "subspace.kernelPreimage"
  (title := /-- 02.03.03 §3.2 核与原像 -/)
  (statement := /-- 令 $\rho=\rho_N$。若 $N$ 的列张成 $\ker[CA;C]$，则 $\ker\rho\subseteq\mathcal O_2\subseteq\mathcal O$，且 $\rho^{-1}(\rho(\mathcal O))=\mathcal O$。 -/)
  (proof := /-- $\ker\rho\subseteq\mathcal O_2$ 由 ker(vecMulLinear N)=row[CA;C] 与二阶滤过识别得到；$\mathcal O_2\subseteq\mathcal O$ 来自滤过单调；原像等式由 comap_map_observable 与 $\ker\rho\subseteq\mathcal O$ 得到。 -/)
  (hasProof := true) (latexEnv := "claim")]
theorem kernel_preimage {p n k : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin p) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K)
    (hN : N.mulVecLin.range = (Matrix.fromRows (C * A) C).mulVecLin.ker) :
    (observablePair (Matrix.vecMulLinear A) (Matrix.vecMulLinear N)).ker ≤
        observableFilter A C 2 ∧
      observableFilter A C 2 ≤ matrixObservable A C ∧
        (maxFeasiblePairSpace A C N).comap
            (observablePair (Matrix.vecMulLinear A) (Matrix.vecMulLinear N)) =
          matrixObservable A C := by
  have hker_le : (observablePair (Matrix.vecMulLinear A) (Matrix.vecMulLinear N)).ker ≤
      observableFilter A C 2 := by
    intro x hx
    have hfst : Matrix.vecMulLinear N x = 0 := by
      have h := congrArg Prod.fst (LinearMap.mem_ker.mp hx)
      simpa [observablePair] using h
    have hker : x ∈ (Matrix.vecMulLinear N).ker := hfst
    rw [ker_rowCompression_eq_rowSpace _ N hN] at hker
    rw [observableFilter_two_eq_rowSpace A C]
    exact hker
  have hle : observableFilter A C 2 ≤ matrixObservable A C :=
    observableStage_le (Matrix.vecMulLinear A) (rowSpace C) 2
  have hpre := matrixObservablePairs_preimage A C N hN
  refine ⟨hker_le, hle, ?_⟩
  simpa [maxFeasiblePairSpace, matrixObservable] using hpre

example : kernel_preimage_statement := @kernel_preimage

/-- 02.03.03 §3.4：最大可行空间包含任意满足压缩条件的行对空间。 -/
@[blueprint "subspace.maximalFeasible"
  (title := /-- 02.03.03 §3.4 最大可行空间 -/)
  (statement := /-- 任意满足 $H_A\subseteq H$ 与逐频率秩条件的行对空间 $\operatorname{row}(H,H_A)$ 都包含于 $W_{\max}=\rho(\mathcal O)$。 -/)
  (proof := /-- 将行对空间写成某行空间在 $\rho$ 下的像；压缩条件给出 $\pi_2\le\pi_1$ 与谱维数相等。observablePair_maximal 说明该行空间落在观测空间内，再取像。 -/)
  (hasProof := true) (latexEnv := "theorem")]
theorem maximal_feasible_space {I : Type*} [Fintype I] {p n k : ℕ} [IsAlgClosed K]
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin p) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K)
    (hN : N.mulVecLin.range = (Matrix.fromRows (C * A) C).mulVecLin.ker)
    (L : Matrix I (Fin n) K)
    (hle : rowSpace (L * (A * N)) ≤ rowSpace (L * N))
    (hspec : ∀ lam : K, (lam • (L * N) - L * (A * N)).rank = (L * N).rank) :
    pairRowSpace (L * N) (L * (A * N)) ≤ maxFeasiblePairSpace A C N := by
  simpa [maxFeasiblePairSpace] using
    le_matrixObservablePairs_of_spectral A C N hN L hle hspec

example : maximal_feasible_space_statement := @maximal_feasible_space

/-- 02.03.03 §3.5：`W_0 ≤ W_max` 等价于 `row L_0 ≤ O`。 -/
@[blueprint "subspace.fixedRowsTest"
  (title := /-- 02.03.03 §3.5 固定行包含检验 -/)
  (statement := /-- $W_0\subseteq W_{\max}$ 当且仅当 $\operatorname{row}L_0\subseteq\mathcal O$。 -/)
  (proof := /-- 把 $W_0$ 写成 $\operatorname{row}L_0$ 在 $\rho$ 下的像；由原像识别，像的包含等价于源行空间包含于 $\mathcal O$。 -/)
  (hasProof := true) (latexEnv := "corollary")]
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
    simpa [maxFeasiblePairSpace, matrixObservable, hpre] using h'
  · intro h
    rw [hW0]
    exact Submodule.map_mono h

example : fixedRows_le_maxFeasible_iff_statement := @fixedRows_le_maxFeasible_iff

end Q1.Observer.Subspace
