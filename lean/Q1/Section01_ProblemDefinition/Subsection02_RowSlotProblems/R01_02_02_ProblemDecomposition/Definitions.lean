import Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.R01_01_01_SystemModel.Main
import Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.R01_02_01_RowSlotModel.Main
import Q1.Tools.LinearAlgebra.Subsection02_Subspaces.Sandwich.Main

/-!
## 数学记号对照

| 纸面 | Lean | 说明 |
|---|---|---|
| $(A,C,L_0)$ | `D : SystemData n p r0` |  |
| $q$ | `q : ℕ` | 总行数；$q\ge r_0$ 编码在 `ValidRowBlock`/`Feasible` 中 |
| $\mathrm{DEC}(q)$ | `DEC D q : Prop` | 判定“存在可行设计”的命题 |
| $\mathrm{MINDEC}$ | `MINDEC D : WithTop ℕ` | `⊤` 对应 $+\infty$ |
| $\mathrm{OPT}$ | `OPT D : WithTop ℕ` | 最小可行观测器阶 |
| $\mathrm{FIND}(q)$ | `FIND D q : Set (Matrix (Fin (q-r0)) (Fin n) ℝ)` | 固定 $q$ 的可行自由行块集合 |
| $\mathrm{FIND}_{\min}(D,q,R)$ | `FIND_min D q R : Prop` | $(q,R)$ 为最优解的关系 |
| $\mathrm{MINFIND}$ | `MINFIND D : Prop` | 仅表示存在最优解 `∃ q R, FIND_min D q R`，不是返回 $(q,R)$ 的构造规格 |

约定：`MINFIND` 是存在性版本；构造规格和算法输出不在 Lean 类型中编码。`⊤` 表示 $+\infty$，`q-r0` 在 $q<r_0$ 时截断为 0，但相应命题由 `r0≤q` 条件排除。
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

/-- 原问题 `MINFIND` 的**存在性**版本：存在最优的 $(q,R)$；不是返回 $(q,R)$ 的构造问题规格。 -/
def MINFIND {n p r0 : ℕ} (D : SystemData n p r0) : Prop :=
  ∃ q R, FIND_min D q R

end Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.ProblemDecomposition
