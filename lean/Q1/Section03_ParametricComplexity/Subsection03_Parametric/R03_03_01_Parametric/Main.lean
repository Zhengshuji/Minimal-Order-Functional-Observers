import Mathlib

/-! 03.03.01 的证明起点。剩余步骤见同目录 TODO_LEAN.md。 -/

namespace Q1.Section03_ParametricComplexity.Subsection03_Parametric.Parametric030301

structure ChartIndex (m r ell : ℕ) where
  t : ℕ
  pivots : Finset (Fin m)
  card_pivots : pivots.card = t
  freeRows : t ≤ r
  ambient : t ≤ 2 * ell
  rank : ℕ
  positive : 0 < rank
  bounded : rank ≤ ell

end Q1.Section03_ParametricComplexity.Subsection03_Parametric.Parametric030301
