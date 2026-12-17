import Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.R01_01_01_SystemModel.Main

/-!
`Q1/Section01_ProblemDefinition/Subsection02_RowSlotProblems/R01_02_01_RowSlotModel/Definitions.lean`

01.02.01 的定义层：规定行模型与有界/无界行槽模型族。
-/

namespace Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.RowSlotModel

open Matrix
open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel

/-- 规定行模型的一个可行设计：自由行块与两条秩条件。 -/
structure RowSlotModel {n p r0 : ℕ} (D : SystemData n p r0) (q : ℕ) where
  R : Matrix (Fin (q - r0)) (Fin n) ℝ
  valid : ValidRowBlock D q R

/-- 行槽模型族：参数集 `Q` 是一个行数区间或全体非负行数。 -/
structure RowSlotFamily {n p r0 : ℕ} (D : SystemData n p r0) where
  Q : Set ℕ
  shape : (∃ W : BoundedWindow r0, Q = Set.Icc W.lo W.hi) ∨ Q = Set.Ici r0

end Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.RowSlotModel
