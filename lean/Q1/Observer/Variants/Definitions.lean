import Architect
import Q1.Observer.Model.Definitions
import Q1.Observer.RowSlots.Definitions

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

namespace Q1.Observer.Variants

open Matrix
open Q1.Observer.Model

/-- 模型上标集。 -/
@[blueprint "def.Mod"
  (title := /-- 01.03.01 §3.9 模型上标 -/)
  (statement := /-- 模型上标集为 $\{\mathrm{slot},\mathrm{full},\mathrm{io}\}$。 -/)
  (hasProof := false) (latexEnv := "definition")]
inductive Mod | slot | full | io

/-- 模型在自由行数 `r` 下的可行约束。 -/
@[blueprint "def.ModelValid"
  (title := /-- 01.03.01 §3.9 三种模型 -/)
  (statement := /-- 普通模型要求有效。满秩模型另要求 $\operatorname{rank}L=q$，输出独立模型要求有效且 $\operatorname{rank}[C;L]=\operatorname{rank}C+q$，其中 $q=r_0+r$。 -/)
  (hasProof := false) (latexEnv := "definition")]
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
@[blueprint "def.ZeroFreeModel"
  (title := /-- 01.03.01 §3.1 零自由行 -/)
  (statement := /-- 自由块有零行，按普通模型检验固定行。 -/)
  (hasProof := false) (latexEnv := "definition")]
def ZeroFreeModel {n p r0 : ℕ} (D : SystemData n p r0)
    (R : Matrix (Fin 0) (Fin n) ℝ) : Prop :=
  ModelValid .slot D 0 R

/-- 行满秩模型。 -/
@[blueprint "def.RowFullRankModel"
  (title := /-- 01.03.01 §3.4 行满秩模型 -/)
  (statement := /-- 有效设计另满足 $\operatorname{rank}[L_0;R]=r_0+r$。 -/)
  (hasProof := false) (latexEnv := "definition")]
def RowFullRankModel {n p r0 : ℕ} (D : SystemData n p r0) (r : ℕ)
    (R : Matrix (Fin r) (Fin n) ℝ) : Prop :=
  ModelValid .full D r R

/-- 输出独立模型。 -/
@[blueprint "def.OutputIndependentModel"
  (title := /-- 01.03.01 §3.6 输出独立模型 -/)
  (statement := /-- 有效设计另满足 $\operatorname{rank}[C;L_0;R]=\operatorname{rank}C+r_0+r$。 -/)
  (hasProof := false) (latexEnv := "definition")]
def OutputIndependentModel {n p r0 : ℕ} (D : SystemData n p r0) (r : ℕ)
    (R : Matrix (Fin r) (Fin n) ℝ) : Prop :=
  ModelValid .io D r R

/-- 给定自由行数的模型可行设计存在。 -/
@[blueprint "def.FeasibleModel"
  (title := /-- 01.03.01 §3.9 模型自由行判定 -/)
  (statement := /-- 存在具有给定自由行数的有效模型设计。 -/)
  (hasProof := false) (latexEnv := "definition")]
def FeasibleModel {n p r0 : ℕ} (μ : Mod) (D : SystemData n p r0) (r : ℕ) : Prop :=
  ∃ R : Matrix (Fin r) (Fin n) ℝ, ModelValid μ D r R

/-- 给定总行数 `q` 的模型可行设计存在。 -/
@[blueprint "def.ModelFeasible"
  (title := /-- 01.03.01 §3.9 模型总行数判定 -/)
  (statement := /-- 总行数至少为固定行数，且差值是可行自由行数。 -/)
  (hasProof := false) (latexEnv := "definition")]
def ModelFeasible {n p r0 : ℕ} (μ : Mod) (D : SystemData n p r0) (q : ℕ) : Prop :=
  r0 ≤ q ∧ FeasibleModel μ D (q - r0)

/-- 固定总行数 `q` 的模型自由行块集合。 -/
@[blueprint "def.ModelFIND"
  (title := /-- 01.03.01 §3.9 模型可行集 -/)
  (statement := /-- 给定 $q$，取所有使 $q\ge r_0$ 且在模型下有效的 $q-r_0$ 行块。 -/)
  (hasProof := false) (latexEnv := "definition")]
def ModelFIND {n p r0 : ℕ} (μ : Mod) (D : SystemData n p r0) (q : ℕ) :
    Set (Matrix (Fin (q - r0)) (Fin n) ℝ) :=
  {R | r0 ≤ q ∧ ModelValid μ D (q - r0) R}

end Q1.Observer.Variants

namespace Q1.Observer.Variants

open Matrix
open Q1.LinearAlgebra.RowCore
open Q1.Observer.Model

/-- 全自由模型的数据：`r₀ = 0`、`L₀ = 0`。 -/
@[blueprint "def.fullFreeData"
  (title := /-- 01.03.01 §3.2 全自由数据 -/)
  (statement := /-- 给定 $A,C$，取零行固定块，允许所有设计行自由选择。 -/)
  (hasProof := false) (latexEnv := "definition")]
def fullFreeData {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) : SystemData n p 0 where
  A := A
  C := C
  L0 := 0

/-- 全自由模型的数据别名。 -/
abbrev FullFreeModel {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) : SystemData n p 0 :=
  fullFreeData A C

end Q1.Observer.Variants
