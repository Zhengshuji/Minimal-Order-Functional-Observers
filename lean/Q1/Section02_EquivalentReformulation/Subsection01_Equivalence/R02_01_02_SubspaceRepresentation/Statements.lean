import Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.R02_01_02_SubspaceRepresentation.Definitions

/-! R02_01_02_SubspaceRepresentation 的独立命题（初步迁移）。 -/

namespace Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.SubspaceRepresentation

open Matrix Module LinearMap
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs
/--
02.01.02.5 $(5a)$ 的投影形式。

原声明注释：02.01.02.5：`(5a)` 的投影形式。

形式化约定：`condA_via_W_statement` 与原定理共享完整类型，变量、实例与假设由 `∀` 显式绑定；该声明只表达本条目已形式化的版本。

覆盖范围：本轮为 Section 02 初步结构迁移；原条目的完整边界与语义复核见 [Section 02 迁移记录](../../../../lean/docs/Section02迁移记录.md)。
-/
abbrev condA_via_W_statement : Prop :=
  ∀ {K : Type*} [Field K] {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k]
    (C CA : Matrix p n K) (L LA : Matrix q n K) (N : Matrix n k K)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker),
    rawAlgebraic C CA L LA ↔
      pi2 (pairRowSpace (L * N) (LA * N)) ≤
        pi1 (pairRowSpace (L * N) (LA * N))

/--
02.01.02.6 $(5b)$ 的投影形式。

原声明注释：02.01.02.6：`(5b)` 的投影形式。

形式化约定：`condB_via_W_statement` 与原定理共享完整类型，变量、实例与假设由 `∀` 显式绑定；该声明只表达本条目已形式化的版本。

覆盖范围：本轮为 Section 02 初步结构迁移；原条目的完整边界与语义复核见 [Section 02 迁移记录](../../../../lean/docs/Section02迁移记录.md)。
-/
abbrev condB_via_W_statement : Prop :=
  ∀ {K : Type*} [Field K] {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k]
    (C CA : Matrix p n K) (L LA : Matrix q n K) (N : Matrix n k K)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker),
    rawSpectral C CA L LA ↔
      ∀ lam : K, Module.finrank K ↥(piLam lam (pairRowSpace (L * N) (LA * N)))
        = Module.finrank K ↥(pi1 (pairRowSpace (L * N) (LA * N)))

/--
02.01.02.7 关键等式。

原声明注释：02.01.02.7：`(5a)∧(5b)` 等价于四个投影都等于 `U`。

形式化约定：`pi1_eq_pi2_eq_pilambda_eq_U_statement` 与原定理共享完整类型，变量、实例与假设由 `∀` 显式绑定；该声明只表达本条目已形式化的版本。

覆盖范围：本轮为 Section 02 初步结构迁移；原条目的完整边界与语义复核见 [Section 02 迁移记录](../../../../lean/docs/Section02迁移记录.md)。
-/
abbrev pi1_eq_pi2_eq_pilambda_eq_U_statement : Prop :=
  ∀ {K : Type*} [Field K] {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k] [DecidableEq q]
    (C CA : Matrix p n K) (L LA : Matrix q n K) (N : Matrix n k K)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker)
    (hA : rawAlgebraic C CA L LA) (hB : rawSpectral C CA L LA),
    pi1 (pairRowSpace (L * N) (LA * N)) =
        pi2 (pairRowSpace (L * N) (LA * N)) ∧
      ∀ lam : K,
        piLam lam (pairRowSpace (L * N) (LA * N)) =
          pi1 (pairRowSpace (L * N) (LA * N))

/--
02.01.02.8 含 $\pi_\infty$ 的等价形式。

原声明注释：02.01.02.8：含 `π_∞` 的等价形式。

形式化约定：`projections_eq_U_iff_statement` 与原定理共享完整类型，变量、实例与假设由 `∀` 显式绑定；该声明只表达本条目已形式化的版本。

覆盖范围：本轮为 Section 02 初步结构迁移；原条目的完整边界与语义复核见 [Section 02 迁移记录](../../../../lean/docs/Section02迁移记录.md)。
-/
abbrev projections_eq_U_iff_statement : Prop :=
  ∀ {K : Type*} [Field K] {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k] [DecidableEq q]
    (C CA : Matrix p n K) (L : Matrix q n K) (N : Matrix n k K) (A : Matrix n n K)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker),
    (rawAlgebraic C CA L (L * A) ∧ rawSpectral C CA L (L * A)) ↔
      ((∀ lam : K, piLam lam (compressedPairSpace L N A) = projectionU L N A) ∧
        piInf (compressedPairSpace L N A) = projectionU L N A)

end Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.SubspaceRepresentation
