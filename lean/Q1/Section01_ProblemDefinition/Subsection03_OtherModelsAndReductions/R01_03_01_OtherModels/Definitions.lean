import Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.R01_01_01_SystemModel.Main
import Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.R01_02_01_RowSlotModel.Main

/-!
`Q1/Section01_ProblemDefinition/Subsection03_OtherModelsAndReductions/R01_03_01_OtherModels/Definitions.lean`

01.03.01 的模型定义层：零自由行、全自由、行满秩、输出独立模型及其可行集。
-/

namespace Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.OtherModels

open Matrix
open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel

/-- 模型上标集。 -/
inductive Mod | slot | full | io

/-- 模型在自由行数 `r` 下的可行约束。 -/
def ModelValid {n p r0 : ℕ} (μ : Mod) (D : SystemData n p r0) (r : ℕ)
    (R : Matrix (Fin r) (Fin n) ℝ) : Prop :=
  match μ with
  | .slot => ValidRows D r R
  | .full =>
      ValidRows D r R ∧ (Matrix.fromRows D.L0 R).rank = r0 + r
  | .io =>
      ValidRows D r R ∧
        (Matrix.fromRows D.C (Matrix.fromRows D.L0 R)).rank =
          D.C.rank + (r0 + r)

/-- 零自由行模型在给定自由行数为 `0` 时的可行块。 -/
def ZeroFreeModel {n p r0 : ℕ} (D : SystemData n p r0)
    (R : Matrix (Fin 0) (Fin n) ℝ) : Prop :=
  ModelValid .slot D 0 R

/-- 行满秩模型。 -/
def RowFullRankModel {n p r0 : ℕ} (D : SystemData n p r0) (r : ℕ)
    (R : Matrix (Fin r) (Fin n) ℝ) : Prop :=
  ModelValid .full D r R

/-- 输出独立模型。 -/
def OutputIndependentModel {n p r0 : ℕ} (D : SystemData n p r0) (r : ℕ)
    (R : Matrix (Fin r) (Fin n) ℝ) : Prop :=
  ModelValid .io D r R

/-- 给定自由行数的模型可行设计存在。 -/
def FeasibleModel {n p r0 : ℕ} (μ : Mod) (D : SystemData n p r0) (r : ℕ) : Prop :=
  ∃ R : Matrix (Fin r) (Fin n) ℝ, ModelValid μ D r R

/-- 给定总行数 `q` 的模型可行设计存在。 -/
def ModelFeasible {n p r0 : ℕ} (μ : Mod) (D : SystemData n p r0) (q : ℕ) : Prop :=
  r0 ≤ q ∧ FeasibleModel μ D (q - r0)

/-- 固定总行数 `q` 的模型自由行块集合。 -/
def ModelFIND {n p r0 : ℕ} (μ : Mod) (D : SystemData n p r0) (q : ℕ) :
    Set (Matrix (Fin (q - r0)) (Fin n) ℝ) :=
  {R | r0 ≤ q ∧ ModelValid μ D (q - r0) R}

end Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.OtherModels
