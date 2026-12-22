import Q1.Section02_EquivalentReformulation.Subsection02_MatrixCompression.R02_02_02_TargetCoordinates.Definitions

/-! R02_02_02_TargetCoordinates 的独立命题（初步迁移）。 -/

namespace Q1.Section02_EquivalentReformulation.Subsection02_MatrixCompression.TargetCoordinates

open Matrix
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs
open Q1.Tools.LinearAlgebra.Subsection03_Projections.StructureBound
open Q1.Section02_EquivalentReformulation.Tools.GeneralizedInverse
open Q1.Section02_EquivalentReformulation.Subsection02_MatrixCompression.FullColumnRank
/--
02.02.02.2 行空间落在 $S$ 中。

原声明注释：02.02.02.2：若 `(H, H_A) = (L N, L A N)` 满足 `(5a)(5b)`，则
`row H_A = row H`，且两者都落在目标行空间 `S = row (A N)` 中。
这是 `Q1.Tools.LinearAlgebra.Subsection03_Projections.StructureBound` 对应声明的 Section 02 薄封装。

形式化约定：`rows_eq_and_subset_targetSpace_statement` 与原定理共享完整类型，变量、实例与假设由 `∀` 显式绑定；该声明只表达本条目已形式化的版本。

覆盖范围：本轮为 Section 02 初步结构迁移；原条目的完整边界与语义复核见 [Section 02 迁移记录](../../../../lean/docs/Section02迁移记录.md)。
-/
abbrev rows_eq_and_subset_targetSpace_statement : Prop :=
  ∀ {K : Type*} [Field K] {q n k : Type*}
    [Fintype q] [Fintype n] [Fintype k] [DecidableEq n]
    (L : Matrix q n K) (A : Matrix n n K) (N : Matrix n k K)
    (hA : compressedAlgebraic (L * N) (L * A * N))
    (hS : compressedSpectral (L * N) (L * A * N)),
    rowSpace (L * A * N) = rowSpace (L * N) ∧
      rowSpace (L * A * N) ≤ targetRowSpace N A

/--
02.02.02.3 空间坐标化。

原声明注释：02.02.02.3：行空间包含于 `row B_S` 时，每个矩阵都可写成坐标矩阵右乘 `B_S`。

形式化约定：`exists_target_coordinates_statement` 与原定理共享完整类型，变量、实例与假设由 `∀` 显式绑定；该声明只表达本条目已形式化的版本。

覆盖范围：本轮为 Section 02 初步结构迁移；原条目的完整边界与语义复核见 [Section 02 迁移记录](../../../../lean/docs/Section02迁移记录.md)。
-/
abbrev exists_target_coordinates_statement : Prop :=
  ∀ {K : Type*} [Field K] {q n k ℓ : ℕ}
    (L : Matrix (Fin q) (Fin n) K) (A : Matrix (Fin n) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K)
    (B_S : Matrix (Fin ℓ) (Fin k) K)
    (hBS : rowSpace B_S = targetRowSpace N A)
    (hA : compressedAlgebraic (L * N) (L * A * N))
    (hS : compressedSpectral (L * N) (L * A * N)),
    ∃ Hhat HAhat : Matrix (Fin q) (Fin ℓ) K,
      L * N = Hhat * B_S ∧ L * A * N = HAhat * B_S

/--
02.02.02.4 两种压缩的合并形式。

原声明注释：02.02.02.4：在坐标 `(Ĥ, Ĥ_A)` 上取公共行基 `T`，得到合并压缩
`Ĥ = X̂ T`、`Ĥ_A = Ĝ T`（`X̂, Ĝ` 列满秩，`T` 行满秩），从而
`H = X̂ T B_S`、`H_A = Ĝ T B_S`。

形式化约定：`combined_two_compressions_statement` 与原定理共享完整类型，变量、实例与假设由 `∀` 显式绑定；该声明只表达本条目已形式化的版本。

覆盖范围：本轮为 Section 02 初步结构迁移；原条目的完整边界与语义复核见 [Section 02 迁移记录](../../../../lean/docs/Section02迁移记录.md)。
-/
abbrev combined_two_compressions_statement : Prop :=
  ∀ {K : Type*} [Field K] {q k ℓ : ℕ}
    (B_S : Matrix (Fin ℓ) (Fin k) K) (hBrank : B_S.rank = ℓ)
    (H HA : Matrix (Fin q) (Fin k) K)
    (Hhat HAhat : Matrix (Fin q) (Fin ℓ) K)
    (hH : H = Hhat * B_S) (hHA : HA = HAhat * B_S)
    (hA : compressedAlgebraic H HA) (hS : compressedSpectral H HA),
    ∃ (ω : ℕ) (Xhat Ghat : Matrix (Fin q) (Fin ω) K)
      (T : Matrix (Fin ω) (Fin ℓ) K),
      H.rank = ω ∧ Hhat.rank = ω ∧
        Xhat.rank = ω ∧ Ghat.rank = ω ∧ T.rank = ω ∧
        Hhat = Xhat * T ∧ HAhat = Ghat * T ∧
        H = Xhat * T * B_S ∧ HA = Ghat * T * B_S

/--
02.02.02.5 坐标恢复。

原声明注释：02.02.02.5：坐标化后的数据恢复原来的矩阵束 `P(λ)`。

形式化约定：`coordinate_recovery_statement` 与原定理共享完整类型，变量、实例与假设由 `∀` 显式绑定；该声明只表达本条目已形式化的版本。

覆盖范围：本轮为 Section 02 初步结构迁移；原条目的完整边界与语义复核见 [Section 02 迁移记录](../../../../lean/docs/Section02迁移记录.md)。
-/
abbrev coordinate_recovery_statement : Prop :=
  ∀ {K : Type*} [Field K] {q k ℓ : ℕ}
    (H HA : Matrix (Fin q) (Fin k) K)
    (Hhat HAhat : Matrix (Fin q) (Fin ℓ) K)
    (B_S : Matrix (Fin ℓ) (Fin k) K)
    (hH : H = Hhat * B_S) (hHA : HA = HAhat * B_S) (lam : K),
    lam • H - HA = (lam • Hhat - HAhat) * B_S

/--
02.02.02.6 两种压缩后的恢复。

原声明注释：02.02.02.6：由 `(X̂, Ĝ, T, B_S)` 恢复原来的矩阵束 `P(λ)`。

形式化约定：`combined_coordinate_recovery_statement` 与原定理共享完整类型，变量、实例与假设由 `∀` 显式绑定；该声明只表达本条目已形式化的版本。

覆盖范围：本轮为 Section 02 初步结构迁移；原条目的完整边界与语义复核见 [Section 02 迁移记录](../../../../lean/docs/Section02迁移记录.md)。
-/
abbrev combined_coordinate_recovery_statement : Prop :=
  ∀ {K : Type*} [Field K] {q k ℓ ω : ℕ}
    (Xhat Ghat : Matrix (Fin q) (Fin ω) K)
    (T : Matrix (Fin ω) (Fin ℓ) K)
    (B_S : Matrix (Fin ℓ) (Fin k) K) (lam : K),
    lam • (Xhat * T * B_S) - Ghat * T * B_S =
      (lam • Xhat - Ghat) * T * B_S

end Q1.Section02_EquivalentReformulation.Subsection02_MatrixCompression.TargetCoordinates
