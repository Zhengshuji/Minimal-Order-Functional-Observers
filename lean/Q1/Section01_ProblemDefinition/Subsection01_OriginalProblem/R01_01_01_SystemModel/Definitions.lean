import Mathlib
import Q1.Tools.LinearAlgebra.RowSpace
import Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion.Definitions
import Q1.Tools.LinearAlgebra.Subsection02_Subspaces.Sandwich.Main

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

namespace Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel

open Matrix
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion

/-- 原问题的数据：$A,C,L_0$ 为实矩阵，固定行块有 $r_0$ 行。 -/
structure SystemData (n p r0 : ℕ) where
  A : Matrix (Fin n) (Fin n) ℝ
  C : Matrix (Fin p) (Fin n) ℝ
  L0 : Matrix (Fin r0) (Fin n) ℝ

/-- 实矩阵逐项复化。 -/
noncomputable def complexify {m : Type*} {n : ℕ} (M : Matrix m (Fin n) ℝ) : Matrix m (Fin n) ℂ :=
  M.map (algebraMap ℝ ℂ)

/-- 代数据条件 $(5a)$：在复化矩阵上计算行堆叠秩。 -/
def rankConditionA {p n : ℕ} {qType : Type*} [Fintype qType]
    (C : Matrix (Fin p) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (L : Matrix qType (Fin n) ℝ) : Prop :=
  rawAlgebraic (complexify C) (complexify (C * A))
    (complexify L) (complexify (L * A))

/-- 谱条件 $(5b)$：对所有复频率 $\lambda$ 计算行堆叠秩。 -/
def rankConditionB {p n : ℕ} {qType : Type*} [Fintype qType]
    (C : Matrix (Fin p) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (L : Matrix qType (Fin n) ℝ) : Prop :=
  rawSpectral (complexify C) (complexify (C * A))
    (complexify L) (complexify (L * A))

/-- 给定自由行数的自由行块同时满足两条秩条件。 -/
def ValidRows {n p r0 : ℕ} (D : SystemData n p r0) (r : ℕ)
    (R : Matrix (Fin r) (Fin n) ℝ) : Prop :=
  rankConditionA D.C D.A (Matrix.fromRows D.L0 R) ∧
    rankConditionB D.C D.A (Matrix.fromRows D.L0 R)

/-- 存在给定自由行数的可行设计。 -/
def FeasibleFree {n p r0 : ℕ} (D : SystemData n p r0) (r : ℕ) : Prop :=
  ∃ R : Matrix (Fin r) (Fin n) ℝ, ValidRows D r R

/-- 行数为 $q$ 的可行设计存在。 -/
def Feasible {n p r0 : ℕ} (D : SystemData n p r0) (q : ℕ) : Prop :=
  r0 ≤ q ∧ FeasibleFree D (q - r0)

/-- 一个固定行数的自由行块同时满足两条秩条件。 -/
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
noncomputable def qMin {n p r0 : ℕ} (D : SystemData n p r0) : WithTop ℕ :=
  minOfNatSet (feasibleRowCounts D)

/-- 有界行数问题的窗口数据。 -/
structure BoundedWindow (r0 : ℕ) where
  lo : ℕ
  hi : ℕ
  hlo : r0 ≤ lo
  hle : lo ≤ hi

/-- 观测器阶。 -/
noncomputable def ord {qType : Type*} [Fintype qType] {n : ℕ}
    (L : Matrix qType (Fin n) ℝ) : ℕ := L.rank

/-- 阶谱：所有可行设计的观测器阶组成的集合。 -/
def orderSpectrum {n p r0 : ℕ} (D : SystemData n p r0) : Set ℕ :=
  {o | ∃ r R, ValidRows D r R ∧ ord (Matrix.fromRows D.L0 R) = o}

/-- 有限个可观测块 `C A^k` (`k = 0,…,n-1`) 的纵向堆叠。 -/
def observabilityRows {K : Type*} [Field K] {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin p) (Fin n) K) :
    Matrix (Fin n × Fin p) (Fin n) K :=
  fun k j => (C * A ^ (k.1 : ℕ)) k.2 j

/-- 可观测行空间
$$
\mathcal O_C=\operatorname{row}[C;CA;\dots;CA^{n-1}].
$$ -/
def observableRowSpace {K : Type*} [Field K] {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin p) (Fin n) K) :
    Submodule K (Fin n → K) :=
  rowSpace (observabilityRows A C)

/-- 可观测行空间的维数 $n_0$。 -/
noncomputable def observableDim {K : Type*} [Field K] {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin p) (Fin n) K) : ℕ :=
  Module.finrank K ↥(observableRowSpace A C)

/-- 功能可观测：固定行块的行空间包含于可观测行空间。 -/
def functionalObservable {n p r0 : ℕ} (D : SystemData n p r0) : Prop :=
  rowSpace D.L0 ≤ observableRowSpace D.A D.C

end Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel

namespace Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel

open Matrix
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
variable {K : Type*} [Field K]

/-- 实向量逐项复化是 `ℂ`-标量与实线性组合相容的映射；这里只使用逐项映射。 -/
def complexifyVec {n : ℕ} (v : Fin n → ℝ) : Fin n → ℂ :=
  fun j => (v j : ℂ)

/-- 存在可行行数时的第一个可行行数。 -/
noncomputable def firstFeasible {n p r0 : ℕ} (D : SystemData n p r0)
    (h : ∃ q, Feasible D q) : ℕ := by
  classical
  exact Nat.find h

end Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel

namespace Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel

open Matrix
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Tools.LinearAlgebra.Subsection02_Subspaces.Sandwich
variable {K : Type*} [Field K]

/-- 第 `i` 个可观测滤过：由 `C, CA, …, CA^{i-1}` 的行张成。 -/
def obsStage {n p : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (C : Matrix (Fin p) (Fin n) K) : ℕ → Submodule K (Fin n → K)
  | 0 => ⊥
  | i + 1 => rowSpace C ⊔ (obsStage A C i).map (Matrix.vecMulLinear A)

end Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel
