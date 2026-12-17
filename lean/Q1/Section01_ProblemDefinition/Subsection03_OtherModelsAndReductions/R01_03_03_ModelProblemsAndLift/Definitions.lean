import Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.R01_03_01_OtherModels.Main
import Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.R01_03_02_ModelRelationsAndReductions.Main

/-!
`Q1/Section01_ProblemDefinition/Subsection03_OtherModelsAndReductions/R01_03_03_ModelProblemsAndLift/Definitions.lean`

01.03.03 的定义层：模型上标的前端/后端、固定行数问题、优化/构造与原问题。
-/

namespace Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.ModelProblemsAndLift

open Matrix
open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel
open Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.OtherModels
open Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.ModelRelationsAndReductions

/-- 模型的行数偏移。 -/
def delta (μ : Mod) (p : ℕ) : ℕ :=
  match μ with
  | .io => p
  | _ => 0

/-- 从目标模型行数回到源模型行数。 -/
def backEndQ (μ : Mod) (p q : ℕ) : ℕ :=
  q - delta μ p

/-- 后端：行数换成源模型行数，自由行块保持为同一矩阵（按等价的自由行索引重排）。 -/
def backEnd {n p r0 : ℕ} (μ : Mod) (q : ℕ)
    (R : Matrix (Fin (q - (r0 + delta μ p))) (Fin n) ℝ) :
    ℕ × Matrix (Fin ((backEndQ μ p q) - r0)) (Fin n) ℝ :=
  (backEndQ μ p q, by
    have h : q - (r0 + delta μ p) = (q - delta μ p) - r0 := by
      cases μ <;> simp [delta] <;> omega
    exact R.submatrix (Fin.cast h.symm) id)

/-- 模型的前端数据变换。 -/
def frontEnd {n p r0 : ℕ} (μ : Mod) (D : SystemData n p r0) :
    Σ r0' : ℕ, SystemData n p r0' :=
  match μ with
  | .slot => ⟨r0, D⟩
  | .full => ⟨r0, D⟩
  | .io => ⟨r0 + p, stackData D⟩

/-- 固定行数模型判定 `DEC^μ(q)`。 -/
def DEC_mu {n p r0 : ℕ} (μ : Mod) (D : SystemData n p r0) (q : ℕ) : Prop :=
  ModelFeasible μ D q

/-- 固定行数模型构造解集 `FIND^μ(q)`。 -/
def FIND_mu_fixed {n p r0 : ℕ} (μ : Mod) (D : SystemData n p r0) (q : ℕ) :
    Set (Matrix (Fin (q - r0)) (Fin n) ℝ) :=
  ModelFIND μ D q

/-- 模型原生最小可行行数 `MINDEC^μ`。 -/
noncomputable def MINDEC_mu {n p r0 : ℕ} (μ : Mod) (D : SystemData n p r0) :
    WithTop ℕ :=
  minOfNatSet {q : ℕ | ModelFeasible μ D q}

/-- 模型原生最小阶的取值集合。 -/
def modelOrders {n p r0 : ℕ} (μ : Mod) (D : SystemData n p r0) : Set ℕ :=
  {o : ℕ | ∃ r : ℕ, ∃ R : Matrix (Fin r) (Fin n) ℝ,
    ModelValid μ D r R ∧ ord (Matrix.fromRows D.L0 R) = o}

/-- 模型原生最小阶 `OPT^μ`。 -/
noncomputable def OPT_mu {n p r0 : ℕ} (μ : Mod) (D : SystemData n p r0) :
    WithTop ℕ :=
  minOfNatSet (modelOrders μ D)

/-- 模型最小阶处的可行构造解。 -/
def FIND_min_mu {n p r0 : ℕ} (μ : Mod) (D : SystemData n p r0) (q : ℕ)
    (R : Matrix (Fin (q - r0)) (Fin n) ℝ) : Prop :=
  r0 ≤ q ∧ ModelValid μ D (q - r0) R ∧
    ord (Matrix.fromRows D.L0 R) = OPT_mu μ D

/-- 模型上标原问题 `MINFIND^μ` 有解。 -/
def MINFIND_mu {n p r0 : ℕ} (μ : Mod) (D : SystemData n p r0) : Prop :=
  ∃ q R, FIND_min_mu μ D q R

end Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.ModelProblemsAndLift
