import Q1.Observer.Subspace.Definitions

/-!
# 02.03.01 商空间与自由行实现：独立陈述

本文件先冻结 02.03.01 的夹逼与可实现性陈述；最小相对维数的陈述在所有前置
引理接入后补充，避免在规格层留下未证明的空壳。
-/

namespace Q1.Observer.Subspace

open Matrix Module
open Q1.LinearAlgebra.RowPair
open Q1.LinearAlgebra.RowCore
open Q1.ControlTheory.Observability.Maximal

variable {K : Type*} [Field K]

/-- 02.03.01 §3.2：夹逼。 -/
abbrev sandwich_statement : Prop :=
  ∀ {K : Type*} [Field K] {r0 r n k : ℕ} (L0 : Matrix (Fin r0) (Fin n) K)
    (R : Matrix (Fin r) (Fin n) K) (N : Matrix (Fin n) (Fin k) K)
    (A : Matrix (Fin n) (Fin n) K),
    fixedRowPairSpace L0 N A ≤ compressedPairSpace (Matrix.fromRows L0 R) N A ∧
    compressedPairSpace (Matrix.fromRows L0 R) N A ≤ targetPairSpace N A ∧
    Module.finrank K ↥(compressedPairSpace (Matrix.fromRows L0 R) N A) ≤
      Module.finrank K ↥(fixedRowPairSpace L0 N A) + r

/-- 02.03.01 §3.6：可实现性的充要条件。 -/
abbrev sandwich_converse_statement : Prop :=
  ∀ {K : Type*} [Field K] {r0 r n k : ℕ} (L0 : Matrix (Fin r0) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K)
    (W : Submodule K ((Fin k → K) × (Fin k → K)))
    (hW0 : fixedRowPairSpace L0 N A ≤ W)
    (hWT : W ≤ targetPairSpace N A)
    (hdim : Module.finrank K ↥W ≤
      Module.finrank K ↥(fixedRowPairSpace L0 N A) + r),
    ∃ R : Matrix (Fin r) (Fin n) K,
      compressedPairSpace (Matrix.fromRows L0 R) N A = W

/-- 02.03.02 §3.1：可行子空间的维数上下界。 -/
abbrev finrank_bounds_statement : Prop :=
  ∀ {K : Type*} [Field K] [IsAlgClosed K] {r0 n k : ℕ}
    (L0 : Matrix (Fin r0) (Fin n) K) (N : Matrix (Fin n) (Fin k) K)
    (A : Matrix (Fin n) (Fin n) K)
    (W : Submodule K ((Fin k → K) × (Fin k → K)))
    (hW : FeasibleSubspace L0 N A W)
    (hω : 0 < Module.finrank K ↥(pi1 W)),
    Module.finrank K ↥(pi1 W) + 1 ≤ Module.finrank K ↥W ∧
      Module.finrank K ↥W ≤ 2 * Module.finrank K ↥(pi1 W)

/-- 02.03.02 §3.2：第一投影的包含关系。 -/
abbrev U_subset_S_statement : Prop :=
  ∀ {K : Type*} [Field K] {r0 n k : ℕ} (L0 : Matrix (Fin r0) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K)
    (W : Submodule K ((Fin k → K) × (Fin k → K)))
    (hW : FeasibleSubspace L0 N A W),
    pi1 W = pi2 W ∧ pi1 W ≤ rowSpace (A * N) ∧ pi2 W ≤ rowSpace (A * N)

/-- 02.03.02 §3.3：可行子空间落在 `T_pair ∩ (S × S)` 中。 -/
abbrev W_subset_inter_statement : Prop :=
  ∀ {K : Type*} [Field K] {r0 n k : ℕ} (L0 : Matrix (Fin r0) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K)
    (W : Submodule K ((Fin k → K) × (Fin k → K)))
    (hW : FeasibleSubspace L0 N A W),
    W ≤ targetPairSpace N A ⊓
      (rowSpace (A * N)).prod (rowSpace (A * N))

/-- 02.03.01 §3.8：最小相对维数等于最小自由行数。 -/
abbrev minFreeRows_eq_minRelativeDim_statement : Prop :=
  ∀ {n p r0 k : ℕ} (D : Q1.Observer.Model.SystemData n p r0)
    (N : Matrix (Fin n) (Fin k) ℝ)
    (hN : N.mulVecLin.range = (Matrix.fromRows (D.C * D.A) D.C).mulVecLin.ker),
    minFreeRows D = minRelativeDim D N

/-- 02.03.03 §3.2：公共行对映射的核、二阶滤过与原像。 -/
abbrev kernel_preimage_statement : Prop :=
  ∀ {K : Type*} [Field K] {p n k : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin p) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K)
    (hN : N.mulVecLin.range = (Matrix.fromRows (C * A) C).mulVecLin.ker),
    (observablePair (Matrix.vecMulLinear A) (Matrix.vecMulLinear N)).ker ≤
        observableFilter A C 2 ∧
      observableFilter A C 2 ≤ matrixObservable A C ∧
        (maxFeasiblePairSpace A C N).comap
            (observablePair (Matrix.vecMulLinear A) (Matrix.vecMulLinear N)) =
          matrixObservable A C

/-- 02.03.03 §3.4：最大可行空间包含每个满足压缩条件的行对空间。 -/
abbrev maximal_feasible_space_statement : Prop :=
  ∀ {K : Type*} [Field K] {I : Type*} [Fintype I] {p n k : ℕ} [IsAlgClosed K]
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin p) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K)
    (hN : N.mulVecLin.range = (Matrix.fromRows (C * A) C).mulVecLin.ker)
    (L : Matrix I (Fin n) K)
    (hle : rowSpace (L * (A * N)) ≤ rowSpace (L * N))
    (hspec : ∀ lam : K, (lam • (L * N) - L * (A * N)).rank = (L * N).rank),
    pairRowSpace (L * N) (L * (A * N)) ≤ maxFeasiblePairSpace A C N

/-- 02.03.03 §3.5：`W_0 ⊆ W_max` 的包含检验。 -/
abbrev fixedRows_le_maxFeasible_iff_statement : Prop :=
  ∀ {K : Type*} [Field K] {I : Type*} [Fintype I] {p n k : ℕ} [IsAlgClosed K]
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin p) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K)
    (hN : N.mulVecLin.range = (Matrix.fromRows (C * A) C).mulVecLin.ker)
    (L0 : Matrix I (Fin n) K),
    pairRowSpace (L0 * N) (L0 * (A * N)) ≤ maxFeasiblePairSpace A C N ↔
      rowSpace L0 ≤ matrixObservable A C

end Q1.Observer.Subspace
