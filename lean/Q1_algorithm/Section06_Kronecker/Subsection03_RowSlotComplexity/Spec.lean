import Q1.Section06_Kronecker.Subsection02_Combinatorics.R06_02_03_Combinatorics.PinnedDP
import Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.R06_03_01_RowSlotOrder.SlotMinimum

/-!
# 06.03.01 行槽最小阶：OPT 的算法规范

Python `solve_row_slots` / `solve_instance` 的 OPT 输出，规范上等于
`finiteSlotOpt cfg sourceSize r₀ s₀`。`Q1` 已证明 `finiteSlotOpt_spec`：
返回 `none` 当且仅当没有可行阶，返回 `some q` 时 `q` 可行且最小。这里把该定理
提升为 `Q1_algorithm` 的算法契约。
-/

namespace Q1_algorithm.Section06_Kronecker.Subsection03_RowSlotComplexity

open Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.RowSlotOrder
open Q1.Section06_Kronecker.Subsection02_Combinatorics.PinnedDP (Config)

/-- Python OPT 的规范输出。 -/
def specOpt (cfg : Config) (sourceSize r0 s0 : ℕ) : Option ℕ :=
  finiteSlotOpt cfg sourceSize r0 s0

/-- OPT 契约：无解时返回 `none`，有解时返回可行且最小的 `q`。 -/
theorem specOpt_spec (cfg : Config) (sourceSize r0 s0 : ℕ) :
    match specOpt cfg sourceSize r0 s0 with
    | none => ∀ q, ¬ FitsDegreeList cfg sourceSize r0 s0 q
    | some q =>
      FitsDegreeList cfg sourceSize r0 s0 q ∧
        ∀ q', FitsDegreeList cfg sourceSize r0 s0 q' → q ≤ q' := by
  unfold specOpt
  exact finiteSlotOpt_spec cfg sourceSize r0 s0

end Q1_algorithm.Section06_Kronecker.Subsection03_RowSlotComplexity
