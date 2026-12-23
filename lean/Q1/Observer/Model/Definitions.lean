import Architect
import Q1.ControlTheory.Observability.Definitions
import Mathlib
import Q1.LinearAlgebra.RowCore.Definitions
import Q1.LinearAlgebra.RowCore.Conditions.Definitions

/-!
## 数学记号对照

| 纸面 | Lean | 说明 |
|---|---|---|
| $(A,C,L_0)$ | `D : SystemData n p r0` | 字段 `D.A`、`D.C`、`D.L0` |
| $r_0$ | `r0` | 固定行数，类型 `ℕ` |
| $L=[L_0;R]$ | `Matrix.fromRows D.L0 R` | 行指标为 `Fin r0 ⊕ Fin r` |
| $\mathcal F_q$ | `Feasible D q` / `FeasibleFree D (q-r0)` | 命题版/存在自由行块版 |
| $\mathcal Q_{\mathrm{feas}}$ | `feasibleRowCounts D` | 可行自然数行数集合 |
| $q_{\min}$ | `qMin D : WithTop ℕ` | `⊤` 对应 $+\infty$ |
| $\operatorname{ord}$ | `ord` | 定义为 `L.rank` |
| $(5a),(5b)$ | `rankConditionA`, `rankConditionB` | 按 §3.2 在复化矩阵上计算 |
| $\Sigma$ | `orderSpectrum D` | 阶谱 |
| $\mathcal O_C$ | `observableRowSpace D.A D.C` | 可观测行空间 |
| $n_0$ | `observableDim D.A D.C` | 可观测行空间维数 |

约定：$q<r_0$ 时自然数减法给出 $q-r_0=0$；是否存在自由行块还由 `ValidRowBlock`/`Feasible` 中的 $r_0\le q$ 条件控制。
-/

namespace Q1.Observer.Model

open Matrix
open Q1.LinearAlgebra.RowCore

/-- 原问题的数据：$A,C,L_0$ 为实矩阵，固定行块有 $r_0$ 行。 -/
@[blueprint "def.SystemData"
  (title := /-- 01.01.01 §3.1 系统数据 -/)
  (statement := /-- 给定实矩阵 $A,C,L_0$，列数为 $n$，行数依次为 $n,p,r_0$。固定块允许有相关行。 -/)
  (hasProof := false) (latexEnv := "definition")]
structure SystemData (n p r0 : ℕ) where
  A : Matrix (Fin n) (Fin n) ℝ
  C : Matrix (Fin p) (Fin n) ℝ
  L0 : Matrix (Fin r0) (Fin n) ℝ

/-- 实矩阵逐项复化。 -/
@[blueprint "def.complexify"
  (title := /-- 01.01.01 §3.1 复化 -/)
  (statement := /-- 逐项沿 $\mathbb R\hookrightarrow\mathbb C$ 映射矩阵，记像为 $M_{\mathbb C}$。 -/)
  (hasProof := false) (latexEnv := "definition")]
noncomputable def complexify {m : Type*} {n : ℕ} (M : Matrix m (Fin n) ℝ) : Matrix m (Fin n) ℂ :=
  M.map (algebraMap ℝ ℂ)

/-- 代数据条件 $(5a)$：在复化矩阵上计算行堆叠秩。 -/
@[blueprint "def.rankConditionA"
  (title := /-- 01.01.01 §3.2 代数条件 -/)
  (statement := /-- 令 $D=[CA;C]$，在复化后要求 $\operatorname{rank}[LA;L;D]=\operatorname{rank}[L;D]$。 -/)
  (hasProof := false) (latexEnv := "definition")]
def rankConditionA {p n : ℕ} {qType : Type*} [Fintype qType]
    (C : Matrix (Fin p) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (L : Matrix qType (Fin n) ℝ) : Prop :=
  rawAlgebraic (complexify C) (complexify (C * A))
    (complexify L) (complexify (L * A))

/-- 谱条件 $(5b)$：对所有复频率 $\lambda$ 计算行堆叠秩。 -/
@[blueprint "def.rankConditionB"
  (title := /-- 01.01.01 §3.2 谱条件 -/)
  (statement := /-- 令 $D=[CA;C]$，对每个 $\lambda\in\mathbb C$ 要求 $\operatorname{rank}[\lambda L-LA;D]=\operatorname{rank}[L;D]$，各块均复化。 -/)
  (hasProof := false) (latexEnv := "definition")]
def rankConditionB {p n : ℕ} {qType : Type*} [Fintype qType]
    (C : Matrix (Fin p) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (L : Matrix qType (Fin n) ℝ) : Prop :=
  rawSpectral (complexify C) (complexify (C * A))
    (complexify L) (complexify (L * A))

/-- 给定自由行数的自由行块同时满足两条秩条件。 -/
@[blueprint "def.ValidRows"
  (title := /-- 01.01.01 §3.3 同一见证 -/)
  (statement := /-- 自由块 $R\in\mathbb R^{r\times n}$ 有效，当且仅当 $L=[L_0;R]$ 同时满足两条秩条件。 -/)
  (hasProof := false) (latexEnv := "definition")]
def ValidRows {n p r0 : ℕ} (D : SystemData n p r0) (r : ℕ)
    (R : Matrix (Fin r) (Fin n) ℝ) : Prop :=
  rankConditionA D.C D.A (Matrix.fromRows D.L0 R) ∧
    rankConditionB D.C D.A (Matrix.fromRows D.L0 R)

/-- 存在给定自由行数的可行设计。 -/
@[blueprint "def.FeasibleFree"
  (title := /-- 01.01.01 §3.3 自由行可行性 -/)
  (statement := /-- 存在有效的 $r$ 行自由块。 -/)
  (hasProof := false) (latexEnv := "definition")]
def FeasibleFree {n p r0 : ℕ} (D : SystemData n p r0) (r : ℕ) : Prop :=
  ∃ R : Matrix (Fin r) (Fin n) ℝ, ValidRows D r R

/-- 行数为 $q$ 的可行设计存在。 -/
@[blueprint "def.Feasible"
  (title := /-- 01.01.01 §3.3 总行数可行性 -/)
  (statement := /-- 要求 $q\ge r_0$ 且存在有效的 $q-r_0$ 行自由块。 -/)
  (hasProof := false) (latexEnv := "definition")]
def Feasible {n p r0 : ℕ} (D : SystemData n p r0) (q : ℕ) : Prop :=
  r0 ≤ q ∧ FeasibleFree D (q - r0)

/-- 一个固定行数的自由行块同时满足两条秩条件。 -/
@[blueprint "def.ValidRowBlock"
  (title := /-- 01.01.01 §3.3 规定行输出 -/)
  (statement := /-- 总行数 $q\ge r_0$，给定的 $R$ 恰有 $q-r_0$ 行且有效。 -/)
  (hasProof := false) (latexEnv := "definition")]
def ValidRowBlock {n p r0 : ℕ} (D : SystemData n p r0) (q : ℕ)
    (R : Matrix (Fin (q - r0)) (Fin n) ℝ) : Prop :=
  r0 ≤ q ∧ ValidRows D (q - r0) R

/-- 把固定行块与自由行块堆叠成总和行块。 -/
abbrev rowBlock {n p r0 r : ℕ} (D : SystemData n p r0)
    (R : Matrix (Fin r) (Fin n) ℝ) : Matrix (Fin r0 ⊕ Fin r) (Fin n) ℝ :=
  Matrix.fromRows D.L0 R

/-- 可行行数集合。 -/
def feasibleRowCounts {n p r0 : ℕ} (D : SystemData n p r0) : Set ℕ :=
  {q | Feasible D q}

/-- 一个可数集合的最小元；空集约定为 `⊤`。 -/
noncomputable def minOfNatSet (S : Set ℕ) : WithTop ℕ := by
  classical
  exact if h : ∃ n, n ∈ S then (Nat.find h : WithTop ℕ) else ⊤

/-- 最小可行行数 $q_{\min}$。 -/
@[blueprint "def.qMin"
  (title := /-- 01.01.01 §3.3 最小总行数 -/)
  (statement := /-- 取所有可行总行数的最小值，空集取 $+\infty$。 -/)
  (hasProof := false) (latexEnv := "definition")]
noncomputable def qMin {n p r0 : ℕ} (D : SystemData n p r0) : WithTop ℕ :=
  minOfNatSet (feasibleRowCounts D)

/-- 有界行数问题的窗口数据。 -/
@[blueprint "def.BoundedWindow"
  (title := /-- 01.01.01 §3.4 有界窗口 -/)
  (statement := /-- 取自然数端点 $r_0\le a\le b$。 -/)
  (hasProof := false) (latexEnv := "definition")]
structure BoundedWindow (r0 : ℕ) where
  lo : ℕ
  hi : ℕ
  hlo : r0 ≤ lo
  hle : lo ≤ hi

/-- 观测器阶。 -/
@[blueprint "def.ord"
  (title := /-- 01.01.01 §3.5 观测器阶 -/)
  (statement := /-- 定义 $\operatorname{ord}(L)=\operatorname{rank}_{\mathbb R} L$。 -/)
  (hasProof := false) (latexEnv := "definition")]
noncomputable def ord {qType : Type*} [Fintype qType] {n : ℕ}
    (L : Matrix qType (Fin n) ℝ) : ℕ := L.rank

/-- 阶谱：所有可行设计的观测器阶组成的集合。 -/
@[blueprint "def.orderSpectrum"
  (title := /-- 01.01.01 §3.5 阶谱 -/)
  (statement := /-- 所有可行总行数及其有效自由块所实现的阶组成的集合。 -/)
  (hasProof := false) (latexEnv := "definition")]
def orderSpectrum {n p r0 : ℕ} (D : SystemData n p r0) : Set ℕ :=
  {o | ∃ r R, ValidRows D r R ∧ ord (Matrix.fromRows D.L0 R) = o}

export Q1.ControlTheory.Observability (observabilityRows
  observableRowSpace
  observableDim
  obsStage)

/-- 功能可观测：固定行块的行空间包含于可观测行空间。 -/
@[blueprint "def.functionalObservable"
  (title := /-- 01.01.01 §3.6 功能可观测性 -/)
  (statement := /-- 要求 $\operatorname{row} L_0\subseteq\mathcal O_C$。 -/)
  (hasProof := false) (latexEnv := "definition")]
def functionalObservable {n p r0 : ℕ} (D : SystemData n p r0) : Prop :=
  rowSpace D.L0 ≤ observableRowSpace D.A D.C

end Q1.Observer.Model

namespace Q1.Observer.Model

open Matrix
open Q1.LinearAlgebra.RowCore
variable {K : Type*} [Field K]

/-- 实向量逐项复化是 `ℂ`-标量与实线性组合相容的映射；这里只使用逐项映射。 -/
def complexifyVec {n : ℕ} (v : Fin n → ℝ) : Fin n → ℂ :=
  fun j => (v j : ℂ)

/-- 存在可行行数时的第一个可行行数。 -/
noncomputable def firstFeasible {n p r0 : ℕ} (D : SystemData n p r0)
    (h : ∃ q, Feasible D q) : ℕ := by
  classical
  exact Nat.find h

end Q1.Observer.Model
