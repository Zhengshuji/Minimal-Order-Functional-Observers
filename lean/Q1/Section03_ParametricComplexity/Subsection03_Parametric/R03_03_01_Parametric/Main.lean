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


/-- `ChartIndex` 的枢轴数不超过环境维数。 -/
theorem ChartIndex.t_le_m {m r ell : ℕ} (c : ChartIndex m r ell) : c.t ≤ m := by
  have h := Finset.card_le_univ c.pivots
  simpa [c.card_pivots] using h

/-- `ChartIndex` 的枢轴数不超过自由行数。 -/
theorem ChartIndex.t_le_r {m r ell : ℕ} (c : ChartIndex m r ell) : c.t ≤ r := c.freeRows

/-- `ChartIndex` 的枢轴数不超过 `2ℓ`。 -/
theorem ChartIndex.t_le_two_ell {m r ell : ℕ} (c : ChartIndex m r ell) : c.t ≤ 2 * ell :=
  c.ambient

/-- `ChartIndex` 的秩为正。 -/
theorem ChartIndex.rank_pos {m r ell : ℕ} (c : ChartIndex m r ell) : 0 < c.rank := c.positive

/-- `ChartIndex` 的秩不超过 `ℓ`。 -/
theorem ChartIndex.rank_le_ell {m r ell : ℕ} (c : ChartIndex m r ell) : c.rank ≤ ell :=
  c.bounded

end Q1.Section03_ParametricComplexity.Subsection03_Parametric.Parametric030301
