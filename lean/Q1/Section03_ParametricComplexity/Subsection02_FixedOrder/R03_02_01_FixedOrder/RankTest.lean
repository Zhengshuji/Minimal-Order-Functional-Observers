import Q1.Section02_FeasibilityCertificates.Subsection01_RankConsistency.R02_01_01_RankConsistency.Claim8_ElemSymm
import Q1.Section02_FeasibilityCertificates.Subsection01_RankConsistency.R02_01_01_RankConsistency.Auxiliary

/-! 03.02.01 的增广秩析取：用 02.01.01 的 elemSymm 判据表述。 -/

namespace Q1.Section03_ParametricComplexity.Subsection02_FixedOrder.PivotChart

open Matrix

open Q1.Section02_FeasibilityCertificates.Subsection01_RankConsistency.RankConsistency
open Q1.Section02_FeasibilityCertificates.Subsection01_RankConsistency.RankConsistency.Claim8ElemSymm

/-- 增广秩不变等价于存在一个 `elemSymm` 见证 `s`：`M` 的 `s` 阶正、增广矩阵的 `s+1` 阶为零。 -/
theorem rank_test_iff_finite_elemSymm {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ) :
    (augment M c).rank = M.rank ↔
      ∃ s ≤ n, 0 < elemSymmGen M s ∧ elemSymmGen (augment M c) (s + 1) = 0 := by
  constructor
  · intro h
    refine ⟨M.rank, ?_, ?_, ?_⟩
    · simpa using M.rank_le_card_width
    · exact (elemSymmGen_pos_iff_rank_ge M M.rank).mpr le_rfl
    · exact (elemSymmGen_eq_zero_iff_rank_lt (augment M c) (M.rank + 1)).mpr (by omega)
  · rintro ⟨s, hs, hpos, hzero⟩
    have hsle : s ≤ M.rank := (elemSymmGen_pos_iff_rank_ge M s).mp hpos
    have hlt : (augment M c).rank < s + 1 :=
      (elemSymmGen_eq_zero_iff_rank_lt (augment M c) (s + 1)).mp hzero
    have hle : M.rank ≤ (augment M c).rank := by
      rw [← withCol_rank_eq_augment]
      exact rank_le_rank_withCol M c
    omega

end Q1.Section03_ParametricComplexity.Subsection02_FixedOrder.PivotChart
