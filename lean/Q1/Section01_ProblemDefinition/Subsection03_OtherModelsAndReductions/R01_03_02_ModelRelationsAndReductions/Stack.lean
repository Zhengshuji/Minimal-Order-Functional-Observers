import Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.R01_03_02_ModelRelationsAndReductions.Auxiliary

/-!
`Q1/Section01_ProblemDefinition/Subsection03_OtherModelsAndReductions/R01_03_02_ModelRelationsAndReductions/Stack.lean`

把输出独立模型的数据 `(A,C,L₀)` 变为固定行块 `[L₀;C]` 的行满秩模型数据。
-/

namespace Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.ModelRelationsAndReductions

open Matrix
open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion
open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel
open Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.OtherModels

/-- 将 `C` 行块并入固定行块，`r₀' = r₀ + p`。 -/
def stackData {n p r0 : ℕ} (D : SystemData n p r0) :
    SystemData n p (r0 + p) where
  A := D.A
  C := D.C
  L0 := rowStack D.L0 D.C

/-- Claim 01.03.02.3 的逐行数等价：输出独立模型与扩张行满秩模型在自由行数 `r` 上等价。 -/
theorem modelValid_io_iff_full_stack {n p r0 : ℕ} (D : SystemData n p r0)
    (hC : D.C.rank = p) (r : ℕ) (R : Matrix (Fin r) (Fin n) ℝ) :
    ModelValid .io D r R ↔ ModelValid .full (stackData D) r R := by
  classical
  let L : Matrix (Fin r0 ⊕ Fin r) (Fin n) ℝ := Matrix.fromRows D.L0 R
  let M : Matrix (Fin p ⊕ (Fin r0 ⊕ Fin r)) (Fin n) ℝ := Matrix.fromRows D.C L
  have hrow : rowSpace (Matrix.fromRows (stackData D).L0 R) = rowSpace M := by
    rw [rowSpace_fromRows, rowSpace_fromRows]
    dsimp [stackData]
    rw [rowSpace_rowStack, rowSpace_fromRows]
    ac_rfl
  have hsrcM : (rankConditionA D.C D.A L ∧ rankConditionB D.C D.A L) ↔
      (rankConditionA D.C D.A M ∧ rankConditionB D.C D.A M) :=
    rankConditions_fromRows_C D.C D.A L
  have htgtM : (rankConditionA D.C D.A (Matrix.fromRows (stackData D).L0 R) ∧
        rankConditionB D.C D.A (Matrix.fromRows (stackData D).L0 R)) ↔
      (rankConditionA D.C D.A M ∧ rankConditionB D.C D.A M) :=
    rankConditions_congr_of_rowSpace_eq D.C D.A hrow
  have hvalid : ValidRows D r R ↔ ValidRows (stackData D) r R := by
    constructor
    · intro h
      exact htgtM.mpr (hsrcM.mp (by simpa [ValidRows, L] using h))
    · intro h
      exact hsrcM.mpr (htgtM.mp (by simpa [ValidRows, stackData] using h))
  have hrank_eq : (Matrix.fromRows (stackData D).L0 R).rank =
      (Matrix.fromRows D.C L).rank := by
    rw [rank_eq_finrank_rowSpace, rank_eq_finrank_rowSpace, hrow]
  constructor
  · rintro ⟨hval, hio⟩
    refine ⟨hvalid.mp hval, ?_⟩
    calc
      (Matrix.fromRows (stackData D).L0 R).rank = (Matrix.fromRows D.C L).rank := hrank_eq
      _ = D.C.rank + (r0 + r) := hio
      _ = (r0 + p) + r := by rw [hC]; omega
  · rintro ⟨hvalT, hrankT⟩
    refine ⟨hvalid.mpr hvalT, ?_⟩
    calc
      (Matrix.fromRows D.C L).rank = (Matrix.fromRows (stackData D).L0 R).rank := hrank_eq.symm
      _ = (r0 + p) + r := hrankT
      _ = D.C.rank + (r0 + r) := by rw [hC]; omega

end Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.ModelRelationsAndReductions
