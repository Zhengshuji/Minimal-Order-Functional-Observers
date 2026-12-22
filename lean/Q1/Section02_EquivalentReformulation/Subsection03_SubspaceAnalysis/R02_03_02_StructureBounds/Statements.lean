import Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.R02_03_01_QuotientFreeRows.Main
import Q1.Tools.LinearAlgebra.Subsection03_Projections.StructureBound.Main

/-! R02_03_02_StructureBounds 的独立命题（初步迁移）。 -/

namespace Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.StructureBounds

open Module LinearMap Matrix
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm
open Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.QuotientFreeRows
/--
02.03.02.1 上下界。

原声明注释：[Claim 3.1] 可行 `W` 的维数上下界：`ω + 1 ≤ dim W ≤ 2ω`，其中 `ω = dim π₁(W)`。

形式化约定：`finrank_bounds_statement` 与原定理共享完整类型，变量、实例与假设由 `∀` 显式绑定；该声明只表达本条目已形式化的版本。

覆盖范围：本轮为 Section 02 初步结构迁移；原条目的完整边界与语义复核见 [Section 02 迁移记录](../../../../lean/docs/Section02迁移记录.md)。
-/
abbrev finrank_bounds_statement : Prop :=
  ∀ {K : Type*} [Field K] [IsAlgClosed K] {r0 n k : ℕ}
    (L0 : Matrix (Fin r0) (Fin n) K) (N : Matrix (Fin n) (Fin k) K)
    (A : Matrix (Fin n) (Fin n) K)
    (W : Submodule K ((Fin k → K) × (Fin k → K)))
    (hW : FeasibleSubspace L0 N A W)
    (hω : 0 < Module.finrank K ↥(pi1 W)),
    Module.finrank K ↥(pi1 W) + 1 ≤ Module.finrank K ↥W ∧
      Module.finrank K ↥W ≤ 2 * Module.finrank K ↥(pi1 W)

/--
02.03.02.2 $U\subseteq S$。

原声明注释：[Claim 3.2] 若 `W` 可行，则 `π₁(W) = π₂(W) = U ⊆ S = row(A*N)`。

形式化约定：`U_subset_S_statement` 与原定理共享完整类型，变量、实例与假设由 `∀` 显式绑定；该声明只表达本条目已形式化的版本。

覆盖范围：本轮为 Section 02 初步结构迁移；原条目的完整边界与语义复核见 [Section 02 迁移记录](../../../../lean/docs/Section02迁移记录.md)。
-/
abbrev U_subset_S_statement : Prop :=
  ∀ {K : Type*} [Field K] {r0 n k : ℕ} (L0 : Matrix (Fin r0) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K)
    (W : Submodule K ((Fin k → K) × (Fin k → K)))
    (hW : FeasibleSubspace L0 N A W),
    pi1 W = pi2 W ∧ pi1 W ≤ rowSpace (A * N) ∧ pi2 W ≤ rowSpace (A * N)

/--
02.03.02.3 $W$ 落在两个子空间的交中。

原声明注释：[Corollary 3.3] 若 `W` 可行，则 `W ⊆ T_pair ∩ (S × S)`。

形式化约定：`W_subset_inter_statement` 与原定理共享完整类型，变量、实例与假设由 `∀` 显式绑定；该声明只表达本条目已形式化的版本。

覆盖范围：本轮为 Section 02 初步结构迁移；原条目的完整边界与语义复核见 [Section 02 迁移记录](../../../../lean/docs/Section02迁移记录.md)。
-/
abbrev W_subset_inter_statement : Prop :=
  ∀ {K : Type*} [Field K] {r0 n k : ℕ} (L0 : Matrix (Fin r0) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K)
    (W : Submodule K ((Fin k → K) × (Fin k → K)))
    (hW : FeasibleSubspace L0 N A W),
    W ≤ targetPairSpace N A ⊓
      (rowSpace (A * N)).prod (rowSpace (A * N))

end Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.StructureBounds
