import Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.R02_01_01_CompressionCriterion.Definitions

/-! R02_01_01_CompressionCriterion 的独立命题（初步迁移）。 -/

namespace Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.CompressionCriterion

open Matrix
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Section02_EquivalentReformulation.Tools.GeneralizedInverse
/--
02.01.01.1 秩恒等式。

原声明注释：02.01.01.1：秩恒等式。

形式化约定：`rank_fromRows_eq_rank_add_rank_mul_statement` 与原定理共享完整类型，变量、实例与假设由 `∀` 显式绑定；该声明只表达本条目已形式化的版本。

覆盖范围：本轮为 Section 02 初步结构迁移；原条目的完整边界与语义复核见 [Section 02 迁移记录](../../../../lean/docs/Section02迁移记录.md)。
-/
abbrev rank_fromRows_eq_rank_add_rank_mul_statement : Prop :=
  ∀ {K : Type*} [Field K] {m n p r : Type*}
    [Fintype m] [Fintype n] [Fintype p] [Fintype r]
    (P : Matrix m n K) (M : Matrix p n K) (N : Matrix n r K)
    (hN : N.mulVecLin.range = P.mulVecLin.ker),
    (Matrix.fromRows P M).rank = P.rank + (M * N).rank

/--
02.01.01.4 $(5a)$ 的行空间形式。

原声明注释：02.01.01.4：`(5a)` 的行空间形式。

形式化约定：`rawAlgebraic_iff_rowSpace_statement` 与原定理共享完整类型，变量、实例与假设由 `∀` 显式绑定；该声明只表达本条目已形式化的版本。

覆盖范围：本轮为 Section 02 初步结构迁移；原条目的完整边界与语义复核见 [Section 02 迁移记录](../../../../lean/docs/Section02迁移记录.md)。
-/
abbrev rawAlgebraic_iff_rowSpace_statement : Prop :=
  ∀ {K : Type*} [Field K] {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k]
    (C CA : Matrix p n K) (L LA : Matrix q n K) (N : Matrix n k K)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker),
    Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion.rawAlgebraic
        C CA L LA ↔
      Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion.rowSpace
        (LA * N) ≤
      Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion.rowSpace
        (L * N)

/--
02.01.01.5 因子化。

原声明注释：02.01.01.5：`(5a)` 的矩阵因子化形式。

形式化约定：`algFactor_iff_rowSpace_statement` 与原定理共享完整类型，变量、实例与假设由 `∀` 显式绑定；该声明只表达本条目已形式化的版本。

覆盖范围：本轮为 Section 02 初步结构迁移；原条目的完整边界与语义复核见 [Section 02 迁移记录](../../../../lean/docs/Section02迁移记录.md)。
-/
abbrev algFactor_iff_rowSpace_statement : Prop :=
  ∀ {K : Type*} [Field K] {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k] [DecidableEq q]
    (C CA : Matrix p n K) (L LA : Matrix q n K) (N : Matrix n k K)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker),
    Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion.rawAlgebraic
        C CA L LA ↔
      ∃ F : Matrix q q K, LA * N = F * (L * N)

/--
02.01.01.6 $(5b)$ 的逐点秩形式。

原声明注释：02.01.01.6：`(5b)` 的逐点秩形式。

形式化约定：`rawSpectral_iff_pointwiseRank_statement` 与原定理共享完整类型，变量、实例与假设由 `∀` 显式绑定；该声明只表达本条目已形式化的版本。

覆盖范围：本轮为 Section 02 初步结构迁移；原条目的完整边界与语义复核见 [Section 02 迁移记录](../../../../lean/docs/Section02迁移记录.md)。
-/
abbrev rawSpectral_iff_pointwiseRank_statement : Prop :=
  ∀ {K : Type*} [Field K] {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k]
    (C CA : Matrix p n K) (L LA : Matrix q n K) (N : Matrix n k K)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker),
    Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion.rawSpectral
        C CA L LA ↔
      ∀ lam : K, (lam • (L * N) - LA * N).rank = (L * N).rank

/--
02.01.01.7 秩相等。

原声明注释：02.01.01.7：`(5b)` 蕴涵 `rank H_A = rank H`。

形式化约定：`rank_HA_eq_rank_H_statement` 与原定理共享完整类型，变量、实例与假设由 `∀` 显式绑定；该声明只表达本条目已形式化的版本。

覆盖范围：本轮为 Section 02 初步结构迁移；原条目的完整边界与语义复核见 [Section 02 迁移记录](../../../../lean/docs/Section02迁移记录.md)。
-/
abbrev rank_HA_eq_rank_H_statement : Prop :=
  ∀ {K : Type*} [Field K] {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k]
    (C CA : Matrix p n K) (L LA : Matrix q n K) (N : Matrix n k K)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker)
    (h : Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion.rawSpectral
      C CA L LA),
    (LA * N).rank = (L * N).rank

/--
02.01.01.9 提升。

原声明注释：02.01.01.9：由底部块恢复 `L = [L_0; R]` 的完整压缩等式。

形式化约定：`lift_compressed_data_statement` 与原定理共享完整类型，变量、实例与假设由 `∀` 显式绑定；该声明只表达本条目已形式化的版本。

覆盖范围：本轮为 Section 02 初步结构迁移；原条目的完整边界与语义复核见 [Section 02 迁移记录](../../../../lean/docs/Section02迁移记录.md)。
-/
abbrev lift_compressed_data_statement : Prop :=
  ∀ {K : Type*} [Field K] {r0 r n k : ℕ}
    (L0 : Matrix (Fin r0) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K)
    (Hf HAf : Matrix (Fin r) (Fin k) K)
    (Md : Matrix (Fin k ⊕ Fin k) (Fin n) K)
    (hMd : Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs.rowPairMatrix N A *
        Md * Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs.rowPairMatrix N A =
      Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs.rowPairMatrix N A)
    (hpair : rowSpace (Matrix.fromCols Hf HAf) ≤
      rowSpace (Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs.rowPairMatrix N A)),
    let R := liftFreeRows Hf HAf Md
    (Matrix.fromRows L0 R) * N = Matrix.fromRows (L0 * N) Hf ∧
      (Matrix.fromRows L0 R) * A * N = Matrix.fromRows (L0 * A * N) HAf

end Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.CompressionCriterion
