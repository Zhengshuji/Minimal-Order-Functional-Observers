import Architect
import Q1.Observer.Variants.Definitions
import Q1.Observer.Reductions.Definitions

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

namespace Q1.Observer.Lifting

open Matrix
open Q1.Observer.Model
open Q1.Observer.Variants
open Q1.Observer.Reductions

/-- 模型的行数偏移。 -/
@[blueprint "def.delta"
  (title := /-- 01.03.03 §3.1 行数偏移 -/)
  (statement := /-- 输出独立模型的偏移为 $p$，其余为零。 -/)
  (hasProof := false) (latexEnv := "definition")]
def delta (μ : Mod) (p : ℕ) : ℕ :=
  match μ with
  | .io => p
  | _ => 0

/-- 从目标模型行数回到源模型行数。 -/
@[blueprint "def.backEndQ"
  (title := /-- 01.03.03 §3.1 行数恢复 -/)
  (statement := /-- 目标行数减去模型偏移，使用自然数截断减法。 -/)
  (hasProof := false) (latexEnv := "definition")]
def backEndQ (μ : Mod) (p q : ℕ) : ℕ :=
  q - delta μ p

/-- 后端：行数换成源模型行数，自由行块保持为同一矩阵（按等价的自由行索引重排）。 -/
@[blueprint "def.backEnd"
  (title := /-- 01.03.03 §3.1 后端恢复 -/)
  (statement := /-- 将总行数减去偏移，依照 $(q-r_0-\delta)=(q-\delta)-r_0$ 重标自由块，保留各项。 -/)
  (hasProof := false) (latexEnv := "definition")]
def backEnd {n p r0 : ℕ} (μ : Mod) (q : ℕ)
    (R : Matrix (Fin (q - (r0 + delta μ p))) (Fin n) ℝ) :
    ℕ × Matrix (Fin ((backEndQ μ p q) - r0)) (Fin n) ℝ :=
  (backEndQ μ p q, by
    have h : q - (r0 + delta μ p) = (q - delta μ p) - r0 := by
      cases μ <;> simp [delta] <;> omega
    exact R.submatrix (Fin.cast h.symm) id)

/-- 模型的前端数据变换。 -/
@[blueprint "def.frontEnd"
  (title := /-- 01.03.03 §3.1 前端变换 -/)
  (statement := /-- 输出独立模型将固定块换成 $[L_0;C]$，其余保留原实例。 -/)
  (hasProof := false) (latexEnv := "definition")]
def frontEnd {n p r0 : ℕ} (μ : Mod) (D : SystemData n p r0) :
    Σ r0' : ℕ, SystemData n p r0' :=
  match μ with
  | .slot => ⟨r0, D⟩
  | .full => ⟨r0, D⟩
  | .io => ⟨r0 + p, stackData D⟩

/-- 固定行数模型判定 `DEC^μ(q)`。 -/
@[blueprint "def.DEC_mu"
  (title := /-- 01.03.03 §3.2 模型判定 -/)
  (statement := /-- 判断给定总行数下是否存在模型可行设计。 -/)
  (hasProof := false) (latexEnv := "definition")]
def DEC_mu {n p r0 : ℕ} (μ : Mod) (D : SystemData n p r0) (q : ℕ) : Prop :=
  ModelFeasible μ D q

/-- 固定行数模型构造解集 `FIND^μ(q)`。 -/
@[blueprint "def.FIND_mu_fixed"
  (title := /-- 01.03.03 §3.2 模型固定行数解集 -/)
  (statement := /-- 返回总行数 $q$ 的模型可行自由块集合。 -/)
  (hasProof := false) (latexEnv := "definition")]
def FIND_mu_fixed {n p r0 : ℕ} (μ : Mod) (D : SystemData n p r0) (q : ℕ) :
    Set (Matrix (Fin (q - r0)) (Fin n) ℝ) :=
  ModelFIND μ D q

/-- 模型原生最小可行行数 `MINDEC^μ`。 -/
@[blueprint "def.MINDEC_mu"
  (title := /-- 01.03.03 §3.3 模型最小行数 -/)
  (statement := /-- 对模型 $\mu$ 可行的总行数取最小值 $m_\mu$，空集取顶。 -/)
  (hasProof := false) (latexEnv := "definition")]
noncomputable def MINDEC_mu {n p r0 : ℕ} (μ : Mod) (D : SystemData n p r0) :
    WithTop ℕ :=
  minOfNatSet {q : ℕ | ModelFeasible μ D q}

/-- 模型原生最小阶的取值集合。 -/
def modelOrders {n p r0 : ℕ} (μ : Mod) (D : SystemData n p r0) : Set ℕ :=
  {o : ℕ | ∃ r : ℕ, ∃ R : Matrix (Fin r) (Fin n) ℝ,
    ModelValid μ D r R ∧ ord (Matrix.fromRows D.L0 R) = o}

/-- 模型原生最小阶 `OPT^μ`。 -/
@[blueprint "def.OPT_mu"
  (title := /-- 01.03.03 §3.3 模型最小阶 -/)
  (statement := /-- 对模型 $\mu$ 可行的阶取最小值 $o_\mu$，空集取顶。 -/)
  (hasProof := false) (latexEnv := "definition")]
noncomputable def OPT_mu {n p r0 : ℕ} (μ : Mod) (D : SystemData n p r0) :
    WithTop ℕ :=
  minOfNatSet (modelOrders μ D)

/-- 模型最小阶处的可行构造解。 -/
@[blueprint "def.FIND_min_mu"
  (title := /-- 01.03.03 §3.3 模型最优构造 -/)
  (statement := /-- 总行数不小于固定行数，设计在指定模型下有效且其阶等于该模型最优值。 -/)
  (hasProof := false) (latexEnv := "definition")]
def FIND_min_mu {n p r0 : ℕ} (μ : Mod) (D : SystemData n p r0) (q : ℕ)
    (R : Matrix (Fin (q - r0)) (Fin n) ℝ) : Prop :=
  r0 ≤ q ∧ ModelValid μ D (q - r0) R ∧
    ord (Matrix.fromRows D.L0 R) = OPT_mu μ D

/-- 模型上标原问题 `MINFIND^μ` 的**存在性**版本；不是返回 $(q,R)$ 的构造问题规格。 -/
@[blueprint "def.MINFIND_mu"
  (title := /-- 01.03.03 §3.4 模型原问题的成功条件 -/)
  (statement := /-- 存在总行数和相应自由块，满足该模型的最优构造关系。 -/)
  (hasProof := false) (latexEnv := "definition")]
def MINFIND_mu {n p r0 : ℕ} (μ : Mod) (D : SystemData n p r0) : Prop :=
  ∃ q R, FIND_min_mu μ D q R

end Q1.Observer.Lifting
