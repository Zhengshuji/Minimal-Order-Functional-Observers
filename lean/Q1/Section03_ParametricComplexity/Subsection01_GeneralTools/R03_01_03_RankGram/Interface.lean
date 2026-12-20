import Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.R03_01_03_RankGram.RankConsistencyMain
import Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.R03_01_03_RankGram.GramCertificateMain
import Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.R03_01_03_RankGram.RankTest
import Q1.Tools.NormalRank

open Matrix

namespace Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.RankGram

open Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.RankGram.RankConsistency
open Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.RankGram.RankConsistency.Claim8ElemSymm
open Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.RankGram.RankConsistency.Claim8Disjunction
open Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.RankGram.RankConsistency.Claim8SumSquares

/-- `AAᵀ` has the same rank as `A`. -/
theorem rank_mul_transpose {m n : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    (A * Aᵀ).rank = A.rank := by
  have h := Matrix.rank_transpose_mul_self (A := Aᵀ)
  simpa [Matrix.transpose_transpose, Matrix.rank_transpose] using h

/-- The rank-test polynomial `P_j(E) = e_j(E Eᵀ)`. -/
noncomputable def rankTestPoly {m n : ℕ} (E : Matrix (Fin m) (Fin n) ℝ) (j : ℕ) : ℝ :=
  elemSymm E j

/-- For `Fin`-indexed matrices, `elemSymmGen` agrees with `elemSymm`. -/
theorem elemSymmGen_eq_elemSymm_fin {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (j : ℕ) :
    elemSymmGen M j = elemSymm M j := by
  rw [elemSymmGen_eq_elemSymm]
  exact (elemSymm_eq_of_gram_eq (M.submatrix id (Fintype.equivFin (Fin n)).symm) M
    (gram_submatrix_equivFin M) j)

/-- Rank consistency in symmetric-polynomial form, with the rank bound. -/
theorem rank_consistency_symmetric {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (c : Fin m → ℝ) :
    (∃ b : Fin n → ℝ, M.mulVec b = c) ↔
      ∃ t : ℕ, t ≤ min m n ∧
        0 < elemSymm M t ∧ elemSymm M (t + 1) = 0 ∧
          elemSymmGen (augment M c) (t + 1) = 0 := by
  constructor
  · intro hsol
    obtain ⟨t, hpos, hzero, hzeroAug⟩ := (claim8_disjunction M c).mp hsol
    have hpos' : 0 < elemSymm M t := by
      rw [← elemSymmGen_eq_elemSymm_fin M t]
      exact hpos
    have hzero' : elemSymm M (t + 1) = 0 := by
      rw [← elemSymmGen_eq_elemSymm_fin M (t + 1)]
      exact hzero
    have hzeroAug' : elemSymmGen (augment M c) (t + 1) = 0 := by
      simpa [withCol_eq_augment] using hzeroAug
    have ht : t ≤ M.rank := (elemSymm_pos_iff_rank_ge M t).mp hpos'
    have hlt : M.rank < t + 1 := (elemSymm_eq_zero_iff_rank_lt M (t + 1)).mp hzero'
    have hrank : M.rank = t := by omega
    have hbound : t ≤ min m n := by
      rw [← hrank]
      exact le_min (by simpa using M.rank_le_card_height)
        (by simpa using M.rank_le_card_width)
    exact ⟨t, hbound, hpos', hzero', hzeroAug'⟩
  · rintro ⟨t, -, hpos, hzero, hzeroAug⟩
    have hposGen : 0 < elemSymmGen M t := by
      rw [elemSymmGen_eq_elemSymm_fin M t]
      exact hpos
    have hzeroGen : elemSymmGen M (t + 1) = 0 := by
      rw [elemSymmGen_eq_elemSymm_fin M (t + 1)]
      exact hzero
    have hzeroAugWithCol : elemSymmGen (withCol M c) (t + 1) = 0 := by
      simpa [withCol_eq_augment] using hzeroAug
    exact (claim8_disjunction M c).mpr ⟨t, hposGen, hzeroGen, hzeroAugWithCol⟩

/-- Gram-certificate input data: a real degree-≤-1 pencil with normal rank `ω ≥ 1`. -/
structure GramCertificateData (m n : ℕ) where
  H0 : Matrix (Fin m) (Fin n) ℝ
  H1 : Matrix (Fin m) (Fin n) ℝ
  ω : ℕ
  hω : 1 ≤ ω
  hnormalRank :
    Q1.Tools.NormalRank.normalRank (Q1.Tools.NormalRank.realPencilToComplex H0 H1) = ω


end Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.RankGram
