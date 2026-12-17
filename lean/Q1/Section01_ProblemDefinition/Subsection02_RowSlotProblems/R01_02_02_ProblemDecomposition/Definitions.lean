import Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.R01_01_01_SystemModel.Main
import Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.R01_02_01_RowSlotModel.Main

/-!
`Q1/Section01_ProblemDefinition/Subsection02_RowSlotProblems/R01_02_02_ProblemDecomposition/Definitions.lean`

01.02.02 的问题定义层：规定行模型上的判定、最优化、构造与原问题。
-/

namespace Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.ProblemDecomposition

open Matrix
open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel

/-- 判定问题 `DEC(q)`：固定总行数 `q` 是否存在可行设计。 -/
def DEC {n p r0 : ℕ} (D : SystemData n p r0) (q : ℕ) : Prop :=
  Feasible D q

/-- 最小可行行数 `MINDEC`。 -/
noncomputable def MINDEC {n p r0 : ℕ} (D : SystemData n p r0) : WithTop ℕ :=
  qMin D

/-- 最优化问题 `OPT`：最小可行观测器阶，空集取 `⊤`。 -/
noncomputable def OPT {n p r0 : ℕ} (D : SystemData n p r0) : WithTop ℕ :=
  minOfNatSet (orderSpectrum D)

/-- 固定行数 `q` 的构造问题解集 `FIND(q)`。 -/
def FIND {n p r0 : ℕ} (D : SystemData n p r0) (q : ℕ) :
    Set (Matrix (Fin (q - r0)) (Fin n) ℝ) :=
  {R | ValidRowBlock D q R}

/-- 在最小可行阶处构造一个可行设计。 -/
def FIND_min {n p r0 : ℕ} (D : SystemData n p r0) (q : ℕ)
    (R : Matrix (Fin (q - r0)) (Fin n) ℝ) : Prop :=
  ValidRowBlock D q R ∧ ord (Matrix.fromRows D.L0 R) = OPT D

/-- 原问题 `MINFIND` 有可行解。 -/
def MINFIND {n p r0 : ℕ} (D : SystemData n p r0) : Prop :=
  ∃ q R, FIND_min D q R

end Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.ProblemDecomposition
