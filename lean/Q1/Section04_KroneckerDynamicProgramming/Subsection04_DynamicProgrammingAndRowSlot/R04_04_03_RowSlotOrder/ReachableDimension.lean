import Mathlib
import Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion.Algebraic

/-! 06.03.01/02 的共享接口：原始实例的实际可达维数。 -/

namespace Q1.Section04_KroneckerDynamicProgramming.Subsection04_DynamicProgrammingAndRowSlot.RowSlotOrder

open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion

open Matrix
open Module

/-- 原始实例在给定可行模型下的实际可达维数：存在可行子空间 `W`，夹在
`row(L₀M)` 与 `row M` 之间，且 `finrank W = w`。 -/
def ReachableDimension {K : Type*} [Field K] {r₀ n m : ℕ}
    (feasible : Submodule K (Fin m → K) → Prop)
    (L₀ : Matrix (Fin r₀) (Fin n) K) (M : Matrix (Fin n) (Fin m) K)
    (w : ℕ) : Prop :=
  ∃ W : Submodule K (Fin m → K), feasible W ∧
    rowSpace (L₀ * M) ≤ W ∧ W ≤ rowSpace M ∧ finrank K W = w

/-- 定义展开：`ReachableDimension` 就是 `hDims` 右侧的三元合取。 -/
theorem reachableDimension_iff {K : Type*} [Field K] {r₀ n m : ℕ}
    (feasible : Submodule K (Fin m → K) → Prop)
    (L₀ : Matrix (Fin r₀) (Fin n) K) (M : Matrix (Fin n) (Fin m) K) (w : ℕ) :
    ReachableDimension feasible L₀ M w ↔
      ∃ W : Submodule K (Fin m → K), feasible W ∧
        rowSpace (L₀ * M) ≤ W ∧ W ≤ rowSpace M ∧ finrank K W = w :=
  Iff.rfl

end Q1.Section04_KroneckerDynamicProgramming.Subsection04_DynamicProgrammingAndRowSlot.RowSlotOrder
