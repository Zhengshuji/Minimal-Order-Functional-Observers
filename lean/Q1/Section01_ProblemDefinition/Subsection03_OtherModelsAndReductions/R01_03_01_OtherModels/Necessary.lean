import Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.R01_03_01_OtherModels.Definitions

/-!
`Q1/Section01_ProblemDefinition/Subsection03_OtherModelsAndReductions/R01_03_01_OtherModels/Necessary.lean`

01.03.01 的可行性必要条件。
-/

namespace Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.OtherModels

open Matrix
open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion
open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel

/-- 三层行堆叠的秩不超过前两层与第三层的秩之和。 -/
theorem rank_fromRows_three_le {p r0 r n : ℕ}
    (C : Matrix (Fin p) (Fin n) ℝ) (L0 : Matrix (Fin r0) (Fin n) ℝ)
    (R : Matrix (Fin r) (Fin n) ℝ) :
    (Matrix.fromRows C (Matrix.fromRows L0 R)).rank ≤
      (Matrix.fromRows C L0).rank + R.rank := by
  rw [rank_eq_finrank_rowSpace, rank_eq_finrank_rowSpace, rank_eq_finrank_rowSpace,
    rowSpace_fromRows, rowSpace_fromRows, rowSpace_fromRows, ← sup_assoc]
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (rowSpace C ⊔ rowSpace L0) (rowSpace R)
  have hinf : Module.finrank ℝ
      ↥((rowSpace C ⊔ rowSpace L0) ⊓ rowSpace R) ≤ Module.finrank ℝ ↥(rowSpace R) :=
    Submodule.finrank_mono inf_le_right
  omega

/-- Claim 01.03.01.5：行满秩模型的必要条件。 -/
theorem rowFullRank_necessary {n p r0 : ℕ} (D : SystemData n p r0) {r : ℕ}
    {R : Matrix (Fin r) (Fin n) ℝ} (h : ModelValid .full D r R) :
    D.L0.rank = r0 ∧ r0 + r ≤ n := by
  rcases h with ⟨_, hLrank⟩
  have hL0le : D.L0.rank ≤ r0 := by
    simpa using Matrix.rank_le_card_height D.L0
  have hRle : R.rank ≤ r := by
    simpa using Matrix.rank_le_card_height R
  have hle : (Matrix.fromRows D.L0 R).rank ≤ D.L0.rank + R.rank :=
    rank_fromRows_le D.L0 R
  have hrank0 : D.L0.rank = r0 := by omega
  have hq : r0 + r ≤ n := by
    have hwidth : (Matrix.fromRows D.L0 R).rank ≤ n := by
      simpa using Matrix.rank_le_card_width (Matrix.fromRows D.L0 R)
    omega
  exact ⟨hrank0, hq⟩

/-- Claim 01.03.01.7：输出独立模型的必要条件。 -/
theorem outputIndependent_necessary {n p r0 : ℕ} (D : SystemData n p r0) {r : ℕ}
    {R : Matrix (Fin r) (Fin n) ℝ} (h : ModelValid .io D r R) :
    D.L0.rank = r0 ∧
      (Matrix.fromRows D.C D.L0).rank = D.C.rank + r0 ∧
      r0 + r ≤ n - D.C.rank ∧
      (Matrix.fromRows D.L0 R).rank = r0 + r := by
  rcases h with ⟨hvalid, hio⟩
  let L := Matrix.fromRows D.L0 R
  have hio' : (Matrix.fromRows D.C L).rank = D.C.rank + (r0 + r) := by
    simpa [L] using hio
  have hLle : L.rank ≤ r0 + r := by
    simpa [L] using Matrix.rank_le_card_height L
  have hCLle : (Matrix.fromRows D.C L).rank ≤ D.C.rank + L.rank :=
    rank_fromRows_le D.C L
  have hLrank : L.rank = r0 + r := by omega
  have hL0le : D.L0.rank ≤ r0 := by
    simpa using Matrix.rank_le_card_height D.L0
  have hRle : R.rank ≤ r := by
    simpa using Matrix.rank_le_card_height R
  have hle : L.rank ≤ D.L0.rank + R.rank := by
    simpa [L] using rank_fromRows_le D.L0 R
  have hrank0 : D.L0.rank = r0 := by omega
  have h1 : (Matrix.fromRows D.C D.L0).rank ≤ D.C.rank + r0 := by
    have hle' : (Matrix.fromRows D.C D.L0).rank ≤ D.C.rank + D.L0.rank :=
      rank_fromRows_le D.C D.L0
    omega
  have h2 : D.C.rank + r0 ≤ (Matrix.fromRows D.C D.L0).rank := by
    have hthree : (Matrix.fromRows D.C (Matrix.fromRows D.L0 R)).rank ≤
        (Matrix.fromRows D.C D.L0).rank + R.rank :=
      rank_fromRows_three_le D.C D.L0 R
    omega
  have hc : (Matrix.fromRows D.C D.L0).rank = D.C.rank + r0 := by omega
  have hq : r0 + r ≤ n - D.C.rank := by
    have hwidth : (Matrix.fromRows D.C L).rank ≤ n := by
      simpa using Matrix.rank_le_card_width (Matrix.fromRows D.C L)
    omega
  exact ⟨hrank0, hc, hq, hLrank⟩

/-- Claim 01.03.01.8：`C` 行满秩时输出独立模型的加强必要条件。 -/
theorem outputIndependent_necessary_of_rankC {n p r0 : ℕ} (D : SystemData n p r0) {r : ℕ}
    {R : Matrix (Fin r) (Fin n) ℝ} (hC : D.C.rank = p)
    (h : ModelValid .io D r R) :
    (Matrix.fromRows D.C D.L0).rank = p + r0 ∧
      r0 + r ≤ n - p ∧
      (Matrix.fromRows D.L0 R).rank = r0 + r ∧
      rowSpace D.L0 ⊓ rowSpace D.C = ⊥ ∧
      D.L0.rank = r0 := by
  have h7 := outputIndependent_necessary D h
  refine ⟨?_, ?_, h7.2.2.2, ?_, h7.1⟩
  · simpa [hC] using h7.2.1
  · simpa [hC] using h7.2.2.1
  · have hsup : (Matrix.fromRows D.C D.L0).rank =
        Module.finrank ℝ ↥(rowSpace D.C ⊔ rowSpace D.L0) := by
      rw [rank_eq_finrank_rowSpace, rowSpace_fromRows]
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq (rowSpace D.C) (rowSpace D.L0)
    have hCdim : Module.finrank ℝ ↥(rowSpace D.C) = p := by
      rw [← rank_eq_finrank_rowSpace, hC]
    have hL0dim : Module.finrank ℝ ↥(rowSpace D.L0) = r0 := by
      rw [← rank_eq_finrank_rowSpace, h7.1]
    have hEq : Module.finrank ℝ ↥(rowSpace D.C) +
        Module.finrank ℝ ↥(rowSpace D.L0) =
        Module.finrank ℝ ↥(rowSpace D.C ⊔ rowSpace D.L0) +
        Module.finrank ℝ ↥(rowSpace D.C ⊓ rowSpace D.L0) := hdim.symm
    have hsupdim : Module.finrank ℝ ↥(rowSpace D.C ⊔ rowSpace D.L0) = p + r0 := by
      rw [← hsup, h7.2.1, hC]
    have hzero : Module.finrank ℝ ↥(rowSpace D.C ⊓ rowSpace D.L0) = 0 := by
      rw [hCdim, hL0dim, hsupdim] at hEq
      omega
    have hzero' : Module.finrank ℝ ↥(rowSpace D.L0 ⊓ rowSpace D.C) = 0 := by
      simpa [inf_comm] using hzero
    exact Submodule.finrank_eq_zero.mp hzero'

end Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.OtherModels
