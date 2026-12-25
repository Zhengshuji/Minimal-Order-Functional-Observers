import Architect
import Mathlib
import Q1.LinearAlgebra.RowPair.Definitions
import Q1.LinearAlgebra.Compression.Definitions
import Q1.Observer.Model.Definitions
import Q1.ControlTheory.Observability.Pair.Definitions

/-!
# 02.03 子空间路径：共同定义

这里放 02.03.01–02.03.03 共用的子空间对象：固定行对空间 `W₀`、目标行对空间、
相对维数、可实现性、可行性与最小自由行数。量词中的域 `K` 是一般域；与实系统
数据关联的最小自由行数使用 `Q1.Observer.Model.SystemData` 的实数定义。
-/

namespace Q1.Observer.Subspace

open Module Matrix
open Q1.LinearAlgebra.RowPair
open Q1.LinearAlgebra.RowCore
open Q1.LinearAlgebra.Compression

variable {K : Type*} [Field K]

/-- 目标行对空间 `T_pair = row [N, A N]`（02.01.02 的 `pairSpace` 的别名）。 -/
abbrev targetPairSpace {n k : Type*} [Fintype n] [Fintype k]
    (N : Matrix n k K) (A : Matrix n n K) : Submodule K ((k → K) × (k → K)) :=
  pairSpace N A

/-- 02.03.01.1：初始子空间 `W₀ = ρ(row L₀)`。
乘积分量写作 `row (L₀ N)` 与 `row (L₀ A N)` 的行对张成。 -/
@[blueprint "def.fixedRowPairSpace"
  (title := /-- 02.03.01 §3.1 固定行对空间 -/)
  (statement := /-- 给定固定行块 $L_0$ 与核基 $N$，定义 $W_0=\rho(\operatorname{row}L_0)=\operatorname{row}(L_0N,\ L_0AN)$。 -/)
  (hasProof := false) (latexEnv := "definition")]
def fixedRowPairSpace {r0 n k : ℕ} (L0 : Matrix (Fin r0) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K) :
    Submodule K ((Fin k → K) × (Fin k → K)) :=
  pairRowSpace (L0 * N) ((L0 * A) * N)

/-- 02.03.01.3：相对维数 `t(W) = dim W − dim W₀`。 -/
@[blueprint "def.relativeDimension"
  (title := /-- 02.03.01 §3.3 相对维数 -/)
  (statement := /-- 对子空间 $W_0,W$，定义 $t(W)=\dim W-\dim W_0$；当 $W_0\subseteq W$ 时它等于 $\dim(W/W_0)$。 -/)
  (hasProof := false) (latexEnv := "definition")]
noncomputable def relativeDimension {V : Type*} [AddCommGroup V] [Module K V]
    (W0 W : Submodule K V) : ℕ :=
  Module.finrank K ↥W - Module.finrank K ↥W0

/-- 02.03.01.4：`W` 由 `r` 行自由块实现：`ρ(row [L₀;R]) = W`。 -/
@[blueprint "def.SubspaceRealization"
  (title := /-- 02.03.01 §3.4 可实现性 -/)
  (statement := /-- 称 $R\in K^{r\times n}$ 实现 $W$，若 $\rho(\operatorname{row}[L_0;R])=W$，即 $\rho(\operatorname{row}R)+W_0=W$。 -/)
  (hasProof := false) (latexEnv := "definition")]
def SubspaceRealization {r0 n k : ℕ} (L0 : Matrix (Fin r0) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K) (r : ℕ)
    (W : Submodule K ((Fin k → K) × (Fin k → K))) : Prop :=
  ∃ R : Matrix (Fin r) (Fin n) K,
    compressedPairSpace (Matrix.fromRows L0 R) N A = W

/-- 02.03.01.5：可行子空间；存在自由行块实现该子空间并满足两条压缩秩条件。 -/
@[blueprint "def.FeasibleSubspace"
  (title := /-- 02.03.01 §3.5 子空间可行性 -/)
  (statement := /-- 称 $W$ 可行，若存在 $r,R$ 使 $W=\rho(\operatorname{row}[L_0;R])$ 且 $L=[L_0;R]$ 的压缩数据满足 $(5a)(5b)$。 -/)
  (hasProof := false) (latexEnv := "definition")]
def FeasibleSubspace {r0 n k : ℕ} (L0 : Matrix (Fin r0) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K)
    (W : Submodule K ((Fin k → K) × (Fin k → K))) : Prop :=
  ∃ (r : ℕ) (R : Matrix (Fin r) (Fin n) K),
    compressedPairSpace (Matrix.fromRows L0 R) N A = W ∧
      compressedAlgebraic ((Matrix.fromRows L0 R) * N)
        ((Matrix.fromRows L0 R) * A * N) ∧
      compressedSpectral ((Matrix.fromRows L0 R) * N)
        ((Matrix.fromRows L0 R) * A * N)

/-- 02.03.01.7：最小自由行数 `t_min = q_min - r₀`；无可行设计取 `⊤`。 -/
@[blueprint "def.minFreeRows"
  (title := /-- 02.03.01 §3.7 最小自由行数 -/)
  (statement := /-- 定义 $t_{\min}=q_{\min}-r_0\in\mathbb N\cup\{+\infty\}$；无可行设计时右侧为 $+\infty$。 -/)
  (hasProof := false) (latexEnv := "definition")]
noncomputable def minFreeRows {n p r0 : ℕ} (D : Q1.Observer.Model.SystemData n p r0) : WithTop ℕ :=
  Q1.Observer.Model.qMin D - (r0 : WithTop ℕ)

/-- 02.03.01.8：由自由行块实现出的子空间的最小相对维数。 -/
@[blueprint "def.minRelativeDim"
  (title := /-- 02.03.01 §3.8 最小相对维数 -/)
  (statement := /-- 取所有由实自由行块 $R$ 实现且满足 $\mathrm{ValidRows}$ 的子空间，其相对维数 $\dim W-\dim W_0$ 的最小值；集合为空时取 $+\infty$。 -/)
  (hasProof := false) (latexEnv := "definition")]
noncomputable def minRelativeDim {n p r0 k : ℕ} (D : Q1.Observer.Model.SystemData n p r0)
    (N : Matrix (Fin n) (Fin k) ℝ) : WithTop ℕ :=
  Q1.Observer.Model.minOfNatSet
    { t : ℕ | ∃ (r : ℕ) (R : Matrix (Fin r) (Fin n) ℝ),
        Q1.Observer.Model.ValidRows D r R ∧
          relativeDimension (K := ℝ)
            (fixedRowPairSpace (K := ℝ) D.L0 N D.A)
            (compressedPairSpace (K := ℝ) (Matrix.fromRows D.L0 R) N D.A) = t }

/-- 02.03.03.1：观测滤过 `O_j = row [C; CA; …; CA^{j-1}]`，`O_0=0`。 -/
@[blueprint "def.observableFilter"
  (title := /-- 02.03.03 §3.1 观测滤过 -/)
  (statement := /-- 对 $j\ge0$ 定义 $\mathcal O_j=\operatorname{row}[C;CA;\dots;CA^{j-1}]$（$j\ge1$），并约定 $\mathcal O_0=0$；记 $\mathcal O=\mathcal O_n$。 -/)
  (hasProof := false) (latexEnv := "definition")]
noncomputable def observableFilter {p n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (C : Matrix (Fin p) (Fin n) K) (j : ℕ) : Submodule K (Fin n → K) :=
  Q1.ControlTheory.Observability.Maximal.observableStage
    (Matrix.vecMulLinear A) (rowSpace C) j

/-- 02.03.03：观测矩阵数据对应的可观测行空间。 -/
abbrev matrixObservable {p n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (C : Matrix (Fin p) (Fin n) K) : Submodule K (Fin n → K) :=
  Q1.ControlTheory.Observability.Maximal.matrixObservable A C

/-- 02.03.03.3：最大可行行对空间候选 `W_max = ρ(O)`。 -/
@[blueprint "def.maxFeasiblePairSpace"
  (title := /-- 02.03.03 §3.3 最大可行候选 -/)
  (statement := /-- 最大可行行空间 $W_{\max}$ 是观测空间 $\mathcal O$ 在公共行对映射 $\rho$ 下的像；下面证明它可行且包含所有可行的 $W$。 -/)
  (hasProof := false) (latexEnv := "definition")]
def maxFeasiblePairSpace {p n k : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (C : Matrix (Fin p) (Fin n) K) (N : Matrix (Fin n) (Fin k) K) :
    Submodule K ((Fin k → K) × (Fin k → K)) :=
  Q1.ControlTheory.Observability.Maximal.matrixObservablePairs A C N

end Q1.Observer.Subspace
