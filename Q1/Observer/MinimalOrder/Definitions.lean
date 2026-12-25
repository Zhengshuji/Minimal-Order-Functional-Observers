import Architect
import Q1.Observer.Subspace.Definitions

/-!
# 02.04 最小阶阈值：共同定义

`tMin` 是自由行数的最小值（即 `qMin - r₀`），`targetRelativeDim` 是目标空间
相对固定空间的最大维数 `m = dim(W_max/W₀)`。存在可行设计时取自然数上界，
否则按文档约定取 `⊤`。
-/

namespace Q1.Observer.MinimalOrder

open Matrix Module
open Q1.Observer.Model
open Q1.Observer.Subspace

variable {n p r0 : ℕ}

/-- 最小自由行数（`qMin` 减去固定行数；无可行设计取 `⊤`）。 -/
noncomputable abbrev tMin (D : SystemData n p r0) : WithTop ℕ :=
  minFreeRows D

/-- 02.04.01.1：最大目标相对维数 `m = dim(Wmax/W0)`；无可行设计取 `⊤`。 -/
@[blueprint "def.targetRelativeDim"
  (title := /-- 02.04.01 §3.1 最大目标维数 -/)
  (statement := /-- 若存在可行设计，则 $m=\dim(W_{\max}/W_0)=t(W_{\max})$；若不存在可行设计，约定 $m=+\infty$。 -/)
  (hasProof := false) (latexEnv := "definition")]
noncomputable def targetRelativeDim {n p r0 k : ℕ} (D : SystemData n p r0)
    (N : Matrix (Fin n) (Fin k) ℝ) : WithTop ℕ := by
  classical
  exact if h : ∃ q, Feasible D q then
    (relativeDimension (K := ℝ) (fixedRowPairSpace (K := ℝ) D.L0 N D.A)
      (maxFeasiblePairSpace (K := ℝ) D.A D.C N) : WithTop ℕ)
  else ⊤

/-- 存在可行设计时，`m` 的自然数版本；用于阈值陈述。 -/
noncomputable def targetRelativeDimNat {n p r0 k : ℕ} (D : SystemData n p r0)
    (N : Matrix (Fin n) (Fin k) ℝ) (h : ∃ q, Feasible D q) : ℕ :=
  relativeDimension (K := ℝ) (fixedRowPairSpace (K := ℝ) D.L0 N D.A)
    (maxFeasiblePairSpace (K := ℝ) D.A D.C N)

end Q1.Observer.MinimalOrder
