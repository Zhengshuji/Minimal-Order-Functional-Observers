import Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.R01_03_01_OtherModels.Main
import Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.R01_03_02_ModelRelationsAndReductions.Main

/-!
## 数学记号对照

| 纸面 | Lean | 说明 |
|---|---|---|
| $\mu\in\mathsf{Mod}$ | `Mod` |  |
| $\Phi_\mu(A,C,L_0)$ | `frontEnd μ D` | `.1` 为新的 $r_0'$，`.2` 为变换后的 `SystemData` |
| $\Psi_\mu$ | `backEnd μ` / `backEndQ` | 行数回退与自由行重排 |
| $\delta_\mu$ | `delta μ p` | $\mu=\mathrm{io}$ 时为 $p$，其余为 0 |
| $\mathrm{DEC}^\mu(q)$ | `DEC_mu μ D q` | 模型原生判定 |
| $\mathrm{FIND}^\mu(q)$ | `FIND_mu_fixed μ D q` | 固定行数构造解集 |
| $\mathrm{MINDEC}^\mu$ | `MINDEC_mu μ D : WithTop ℕ` |  |
| $\mathrm{OPT}^\mu$ | `OPT_mu μ D : WithTop ℕ` |  |
| $\mathrm{FIND}_{\min}^{\mu}$ | `FIND_min_mu μ D q R` | 最优解关系 |
| $\mathrm{MINFIND}^{\mu}$ | `MINFIND_mu μ D : Prop` | 仅表示存在最优解；不是返回 $(q,R)$ 的构造规格 |
| $q_{\min}$ | `qMin` | 后继 Result 01.02.02 的最小行数 |

约定：`frontEnd .io D` 使用 `stackData D`（把 $C$ 并入固定行块）；`MINFIND_mu` 是存在性版本。部分前端公式的 Lean 假设比正文列出的条件更宽（例如 slot 分支不假设 $\operatorname{rank}L_0=r_0$），各 Statement 的注释中有说明。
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

/-- 模型上标原问题 `MINFIND^μ` 的**存在性**版本；不是返回 $(q,R)$ 的构造问题规格。 -/
def MINFIND_mu {n p r0 : ℕ} (μ : Mod) (D : SystemData n p r0) : Prop :=
  ∃ q R, FIND_min_mu μ D q R

end Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.ModelProblemsAndLift
