import Q1.Section02_EquivalentReformulation.Subsection04_MinimalOrder.R02_04_01_OrderThreshold.Definitions

/-! R02_04_01_OrderThreshold 的独立命题（初步迁移）。 -/

namespace Q1.Section02_EquivalentReformulation.Subsection04_MinimalOrder.OrderThreshold

open Matrix Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.QuotientFreeRows
open Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.MaxFeasibleSpace
open Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm
/--
02.04.01.4 最小阶阈值定理。

原声明注释：02.04.01.4：阈值定理，按总行数 `r₀+r` 表述。

形式化约定：`qMin_threshold_statement` 与原定理共享完整类型，变量、实例与假设由 `∀` 显式绑定；该声明只表达本条目已形式化的版本。

覆盖范围：本轮为 Section 02 初步结构迁移；原条目的完整边界与语义复核见 [Section 02 迁移记录](../../../../lean/docs/Section02迁移记录.md)。
-/
abbrev qMin_threshold_statement : Prop :=
  ∀ {K : Type*} [Field K] {p r0 n : ℕ} (C : Matrix (Fin p) (Fin n) K)
    (A : Matrix (Fin n) (Fin n) K) (L0 : Matrix (Fin r0) (Fin n) K) (r : ℕ),
    totalDEC C A L0 (r0 + r) ↔ tMin C A L0 ≤ (r : WithTop ℕ)

/--
02.04.01.2 结构上界。

原声明注释：02.04.01.2：若存在可行解，最小自由行数不超过 `2ℓ`。

形式化约定：`tMin_le_two_ell_statement` 与原定理共享完整类型，变量、实例与假设由 `∀` 显式绑定；该声明只表达本条目已形式化的版本。

覆盖范围：本轮为 Section 02 初步结构迁移；原条目的完整边界与语义复核见 [Section 02 迁移记录](../../../../lean/docs/Section02迁移记录.md)。
-/
abbrev tMin_le_two_ell_statement : Prop :=
  ∀ {K : Type*} [Field K] {p r0 n k : ℕ} (C : Matrix (Fin p) (Fin n) K)
    (A : Matrix (Fin n) (Fin n) K) (L0 : Matrix (Fin r0) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K)
    (hN : N.mulVecLin.range = (Matrix.fromRows (C * A) C).mulVecLin.ker)
    (h : ∃ r, freeDEC C A L0 r),
    tMin C A L0 ≤
      ((2 * Module.finrank K ↥(rowSpace (A * N)) : ℕ) : WithTop ℕ)

/--
02.04.01.3 饱和阈值。

原声明注释：02.04.01.3：`q₀ = r₀ + 2ℓ` 处的饱和性。

形式化约定：`DEC_saturation_slot_two_ell_statement` 与原定理共享完整类型，变量、实例与假设由 `∀` 显式绑定；该声明只表达本条目已形式化的版本。

覆盖范围：本轮为 Section 02 初步结构迁移；原条目的完整边界与语义复核见 [Section 02 迁移记录](../../../../lean/docs/Section02迁移记录.md)。
-/
abbrev DEC_saturation_slot_two_ell_statement : Prop :=
  ∀ {K : Type*} [Field K] {p r0 n k : ℕ}
    (C : Matrix (Fin p) (Fin n) K) (A : Matrix (Fin n) (Fin n) K)
    (L0 : Matrix (Fin r0) (Fin n) K) (N : Matrix (Fin n) (Fin k) K)
    (hN : N.mulVecLin.range = (Matrix.fromRows (C * A) C).mulVecLin.ker)
    {q : ℕ} (hq : r0 + 2 * Module.finrank K ↥(rowSpace (A * N)) ≤ q),
    totalDEC C A L0 (r0 + 2 * Module.finrank K ↥(rowSpace (A * N))) ↔
      totalDEC C A L0 q

/--
02.04.01.3 饱和阈值。

原声明注释：02.04.01.3：`q₀ = r₀ + m` 处的饱和性。

形式化约定：`DEC_saturation_slot_targetDim_statement` 与原定理共享完整类型，变量、实例与假设由 `∀` 显式绑定；该声明只表达本条目已形式化的版本。

覆盖范围：本轮为 Section 02 初步结构迁移；原条目的完整边界与语义复核见 [Section 02 迁移记录](../../../../lean/docs/Section02迁移记录.md)。
-/
abbrev DEC_saturation_slot_targetDim_statement : Prop :=
  ∀ {K : Type*} [Field K] {p r0 n k : ℕ} [IsAlgClosed K]
    (C : Matrix (Fin p) (Fin n) K) (A : Matrix (Fin n) (Fin n) K)
    (L0 : Matrix (Fin r0) (Fin n) K) (N : Matrix (Fin n) (Fin k) K)
    (hN : N.mulVecLin.range = (Matrix.fromRows (C * A) C).mulVecLin.ker)
    (h : ∃ r, freeDEC C A L0 r) {q : ℕ}
    (hq : r0 + targetRelativeDimNat C A L0 N h ≤ q),
    totalDEC C A L0 (r0 + targetRelativeDimNat C A L0 N h) ↔ totalDEC C A L0 q

end Q1.Section02_EquivalentReformulation.Subsection04_MinimalOrder.OrderThreshold
