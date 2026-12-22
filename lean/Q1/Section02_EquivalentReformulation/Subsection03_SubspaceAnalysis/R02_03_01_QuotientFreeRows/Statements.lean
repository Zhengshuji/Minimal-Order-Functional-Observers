import Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.R02_03_01_QuotientFreeRows.Definitions

/-! R02_03_01_QuotientFreeRows 的独立命题（初步迁移）。 -/

namespace Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.QuotientFreeRows

open Module LinearMap Matrix
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs
open Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm
open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel
open Q1.Section02_EquivalentReformulation.Tools.PairBridge
/--
02.03.01.2 夹逼。

原声明注释：[Claim 3.2] 夹逼：对任意 `R`，`W₀ ⊆ W ⊆ T_pair` 且 `dim W ≤ dim W₀ + r`。

形式化约定：`sandwich_statement` 与原定理共享完整类型，变量、实例与假设由 `∀` 显式绑定；该声明只表达本条目已形式化的版本。

覆盖范围：本轮为 Section 02 初步结构迁移；原条目的完整边界与语义复核见 [Section 02 迁移记录](../../../../lean/docs/Section02迁移记录.md)。
-/
abbrev sandwich_statement : Prop :=
  ∀ {K : Type*} [Field K] {r0 r n k : ℕ} (L0 : Matrix (Fin r0) (Fin n) K)
    (R : Matrix (Fin r) (Fin n) K) (N : Matrix (Fin n) (Fin k) K)
    (A : Matrix (Fin n) (Fin n) K),
    fixedRowPairSpace L0 N A ≤ compressedPairSpace (Matrix.fromRows L0 R) N A ∧
    compressedPairSpace (Matrix.fromRows L0 R) N A ≤ targetPairSpace N A ∧
    Module.finrank K ↥(compressedPairSpace (Matrix.fromRows L0 R) N A) ≤
      Module.finrank K ↥(fixedRowPairSpace L0 N A) + r

/--
02.03.01.6 可实现性的充要条件。

原声明注释：[Claim 3.6] 可实现性的充要条件（逆向）：若 `W₀ ⊆ W ⊆ T_pair` 且
`dim W ≤ dim W₀ + r`，则存在恰有 `r` 行的 `R` 实现 `W`。

形式化约定：`sandwich_converse_statement` 与原定理共享完整类型，变量、实例与假设由 `∀` 显式绑定；该声明只表达本条目已形式化的版本。

覆盖范围：本轮为 Section 02 初步结构迁移；原条目的完整边界与语义复核见 [Section 02 迁移记录](../../../../lean/docs/Section02迁移记录.md)。
-/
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

/--
02.03.01.8 最小相对维数。

原声明注释：[Claim 3.8] 最小相对维数等于最小自由行数；无可行设计时两边同为 `⊤`。

形式化约定：`minFreeRows_eq_minRelativeDim_statement` 与原定理共享完整类型，变量、实例与假设由 `∀` 显式绑定；该声明只表达本条目已形式化的版本。

覆盖范围：本轮为 Section 02 初步结构迁移；原条目的完整边界与语义复核见 [Section 02 迁移记录](../../../../lean/docs/Section02迁移记录.md)。
-/
abbrev minFreeRows_eq_minRelativeDim_statement : Prop :=
  ∀ {n p r0 k : ℕ} (D : SystemData n p r0)
    (N : Matrix (Fin n) (Fin k) ℝ)
    (hN : N.mulVecLin.range = (Matrix.fromRows (D.C * D.A) D.C).mulVecLin.ker),
    minFreeRows D = minRelativeDim D N

end Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.QuotientFreeRows
