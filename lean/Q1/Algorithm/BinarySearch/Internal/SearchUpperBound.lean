import Q1.Observer.Optimization.Main
import Q1.Algorithm.BinarySearch.Statements

namespace Q1.Algorithm.BinarySearch

open Q1.Observer.Model
open Q1.Observer.Optimization

/-- 功能可观测时，最小可行行数不超过全局上界 `r₀ + n₀ - rank L₀`。 -/
theorem qMin_le_globalUpper_of_functionalObservable {n p r0 : ℕ}
    (D : SystemData n p r0) (hn : 1 ≤ n) (hobs : functionalObservable D) :
    qMin D ≤ (r0 + observableDim D.A D.C - D.L0.rank : WithTop ℕ) := by
  exact qMin_le_of_feasible D (exists_feasible_of_functionalObservable D hn hobs)

end Q1.Algorithm.BinarySearch
