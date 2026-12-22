import Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.R01_01_01_SystemModel.Main
import Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.R01_02_01_RowSlotModel.Main

/-!
## 数学记号对照

| 纸面 | Lean | 说明 |
|---|---|---|
| $\mu\in\{\mathrm{slot},\mathrm{full},\mathrm{io}\}$ | `Mod` | `slot`,`full`,`io` |
| $\mathcal F_q^{\mu}$ | `ModelFIND μ D q` | 带 $r_0\le q$ 条件的自由行块集合 |
| 模型可行约束 | `ModelValid μ D r R` | 以自由行数 $r$ 参数化 |
| $\mathcal F_q^{\mu}\ne\varnothing$ | `ModelFeasible μ D q` |  |
| $q=r_0+r$ | `FeasibleModel μ D r` / `ModelValid` | 自由行数 $r$ 的版本 |
| 全自由模型 | `fullFreeData A C` | $r_0=0$、$L_0=0$ |
| $R\in\mathcal F_q^{\mathrm{full}}$ | `ModelValid .full D r R` |  |
| $R\in\mathcal F_q^{\mathrm{io}}$ | `ModelValid .io D r R` |  |

约定：模型定义以自由行数 $r$ 为参数；总行数 $q=r_0+r$ 只在 `ModelFIND`/`ModelFeasible` 中显式出现。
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

namespace Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.OtherModels

open Matrix
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel

/-- 全自由模型的数据：`r₀ = 0`、`L₀ = 0`。 -/
def fullFreeData {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) : SystemData n p 0 where
  A := A
  C := C
  L0 := 0

/-- 全自由模型的数据别名。 -/
abbrev FullFreeModel {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) : SystemData n p 0 :=
  fullFreeData A C

end Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.OtherModels
