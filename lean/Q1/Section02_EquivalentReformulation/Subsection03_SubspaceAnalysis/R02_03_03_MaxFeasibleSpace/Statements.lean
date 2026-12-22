import Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.R02_03_03_MaxFeasibleSpace.Definitions

/-! R02_03_03_MaxFeasibleSpace 的独立命题（初步迁移）。 -/

namespace Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.MaxFeasibleSpace

open Module Matrix
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm
open Q1.Section02_EquivalentReformulation.Tools.Observable
/--
02.03.03.2 核与原像。

原声明注释：02.03.03.2：核与原像的通用引理。

形式化约定：`comap_map_observable_statement` 与原定理共享完整类型，变量、实例与假设由 `∀` 显式绑定；该声明只表达本条目已形式化的版本。

覆盖范围：本轮为 Section 02 初步结构迁移；原条目的完整边界与语义复核见 [Section 02 迁移记录](../../../../lean/docs/Section02迁移记录.md)。
-/
abbrev comap_map_observable_statement : Prop :=
  ∀ {K : Type*} [Field K] {E V : Type*} [AddCommGroup E] [Module K E]
    [AddCommGroup V] [Module K V] (ρ : E →ₗ[K] V) (O : Submodule K E)
    (hker : LinearMap.ker ρ ≤ O),
    (O.map ρ).comap ρ = O

/--
02.03.03.4 最大可行空间。

原声明注释：02.03.03.4：任意可行行对空间都包含在最大候选内。

形式化约定：`maximal_feasible_space_statement` 与原定理共享完整类型，变量、实例与假设由 `∀` 显式绑定；该声明只表达本条目已形式化的版本。

覆盖范围：本轮为 Section 02 初步结构迁移；原条目的完整边界与语义复核见 [Section 02 迁移记录](../../../../lean/docs/Section02迁移记录.md)。
-/
abbrev maximal_feasible_space_statement : Prop :=
  ∀ {K : Type*} [Field K] {I : Type*} [Fintype I] {p n k : ℕ} [IsAlgClosed K]
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin p) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K)
    (hN : N.mulVecLin.range = (Matrix.fromRows (C * A) C).mulVecLin.ker)
    (L : Matrix I (Fin n) K)
    (hle : rowSpace (L * (A * N)) ≤ rowSpace (L * N))
    (hspec : ∀ lam : K, (lam • (L * N) - L * (A * N)).rank = (L * N).rank),
    pairRowSpace (L * N) (L * (A * N)) ≤ maxFeasiblePairSpace A C N

/--
02.03.03.5 $W_0$ 的包含检验。

原声明注释：02.03.03.5：`W_0 ≤ W_max` 等价于 `row L_0` 落在观测空间中。

形式化约定：`fixedRows_le_maxFeasible_iff_statement` 与原定理共享完整类型，变量、实例与假设由 `∀` 显式绑定；该声明只表达本条目已形式化的版本。

覆盖范围：本轮为 Section 02 初步结构迁移；原条目的完整边界与语义复核见 [Section 02 迁移记录](../../../../lean/docs/Section02迁移记录.md)。
-/
abbrev fixedRows_le_maxFeasible_iff_statement : Prop :=
  ∀ {K : Type*} [Field K] {I : Type*} [Fintype I] {p n k : ℕ} [IsAlgClosed K]
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin p) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K)
    (hN : N.mulVecLin.range = (Matrix.fromRows (C * A) C).mulVecLin.ker)
    (L0 : Matrix I (Fin n) K),
    pairRowSpace (L0 * N) (L0 * (A * N)) ≤ maxFeasiblePairSpace A C N ↔
      rowSpace L0 ≤ matrixObservable A C

end Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.MaxFeasibleSpace
