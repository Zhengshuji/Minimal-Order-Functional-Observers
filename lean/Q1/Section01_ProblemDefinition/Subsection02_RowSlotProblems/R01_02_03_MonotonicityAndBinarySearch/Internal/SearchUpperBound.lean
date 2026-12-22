import Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.R01_02_03_MonotonicityAndBinarySearch.Statements

namespace Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.MonotonicityAndBinarySearch

open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel
open Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.ProblemDecomposition

/-- 功能可观测时，最小可行行数不超过全局上界 `r₀ + n₀ - rank L₀`。 -/
theorem qMin_le_globalUpper_of_functionalObservable {n p r0 : ℕ}
    (D : SystemData n p r0) (hn : 1 ≤ n) (hobs : functionalObservable D) :
    qMin D ≤ (r0 + observableDim D.A D.C - D.L0.rank : WithTop ℕ) := by
  exact qMin_le_of_feasible D (exists_feasible_of_functionalObservable D hn hobs)

end Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.MonotonicityAndBinarySearch
