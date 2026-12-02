import Q1.Section02_FeasibilityCertificates.Subsection01_RankConsistency.R02_01_01_RankConsistency.Auxiliary
import Q1.Section02_FeasibilityCertificates.Subsection01_RankConsistency.R02_01_01_RankConsistency.Claim8_ElemSymm
import Q1.Section02_FeasibilityCertificates.Subsection01_RankConsistency.R02_01_01_RankConsistency.Claim8_Disjunction
import Q1.Section02_FeasibilityCertificates.Subsection01_RankConsistency.R02_01_01_RankConsistency.Claim8_SumSquares
import Q1.Section02_FeasibilityCertificates.Subsection01_RankConsistency.R02_01_01_RankConsistency.MinorFamilyBridge

/-!
`Q1/Section02_FeasibilityCertificates/Subsection01_RankConsistency/R02_01_01_RankConsistency/Main.lean`

01.01.01 结论 9（秩一致判据）：`∃ b, M b = c` 当且仅当
`rank (MMᵀ) = rank (MMᵀ + ccᵀ)`；等价地，接一列 `c` 不升秩。
-/

open Matrix

namespace Q1.Section02_FeasibilityCertificates.Subsection01_RankConsistency.RankConsistency

/-- **结论 9（秩一致判据）**：对实矩阵 `M` 与实向量 `c`，

`(∃ b, M b = c) ↔ (rank (MMᵀ) = rank (MMᵀ + ccᵀ))`，

并同时给出等价的增广秩形式 `rank [M c] = rank M`。 -/
theorem rank_consistency {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ) :
    (∃ b : Fin n → ℝ, M.mulVec b = c) ↔
      ((M * Mᵀ).rank = (M * Mᵀ + Matrix.vecMulVec c c).rank ∧
        (augment M c).rank = M.rank) := by
  have hgram := exists_mulVec_eq_iff_rank_gram M c
  constructor
  · intro h
    refine ⟨hgram.mp h, ?_⟩
    have h' : ∃ b : Fin n → ℝ, M.mulVecLin b = c := by
      obtain ⟨b, hb⟩ := h
      exact ⟨b, by rwa [Matrix.mulVecLin_apply]⟩
    exact (rank_augment_eq_iff M c).mpr ((exists_solution_iff_mem_range M.mulVecLin c).mp h')
  · rintro ⟨h1, _⟩
    exact hgram.mpr h1

end Q1.Section02_FeasibilityCertificates.Subsection01_RankConsistency.RankConsistency
