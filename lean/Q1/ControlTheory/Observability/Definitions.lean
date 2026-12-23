import Architect
import Q1.LinearAlgebra.RowCore.Definitions

/-! 可观测行空间及其有限步滤过。只依赖域上的矩阵，不需要观测器或设计模型。 -/
namespace Q1.ControlTheory.Observability
open Matrix
open Q1.LinearAlgebra.RowCore
variable {K : Type*} [Field K]

/-- 有限个可观测块 `C A^k` (`k = 0,…,n-1`) 的纵向堆叠。 -/
def observabilityRows {K : Type*} [Field K] {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin p) (Fin n) K) :
    Matrix (Fin n × Fin p) (Fin n) K :=
  fun k j => (C * A ^ (k.1 : ℕ)) k.2 j

/-- 可观测行空间
$$
\mathcal O_C=\operatorname{row}[C;CA;\dots;CA^{n-1}].
$$ -/
@[blueprint "def.observableRowSpace"
  (title := /-- 01.01.01 §3.6 可观测行空间 -/)
  (statement := /-- 令 $\mathcal O_C$ 为 $CA^i$ 在 $0\le i<n$ 时所有行的张成空间。 -/)
  (hasProof := false) (latexEnv := "definition")]
def observableRowSpace {K : Type*} [Field K] {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin p) (Fin n) K) :
    Submodule K (Fin n → K) :=
  rowSpace (observabilityRows A C)

/-- 可观测行空间的维数 $n_0$。 -/
@[blueprint "def.observableDim"
  (title := /-- 01.01.01 §3.6 可观测维数 -/)
  (statement := /-- 记 $n_0=\dim\mathcal O_C$。 -/)
  (hasProof := false) (latexEnv := "definition")]
noncomputable def observableDim {K : Type*} [Field K] {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin p) (Fin n) K) : ℕ :=
  Module.finrank K ↥(observableRowSpace A C)

/-- 第 `i` 个可观测滤过：由 `C, CA, …, CA^{i-1}` 的行张成。 -/
@[blueprint "def.obsStage"
  (title := /-- 01.01.01 §3.6 可观测滤过 -/)
  (statement := /-- 任意域上令 $V_0=0$，$V_{i+1}=\operatorname{row} C+V_i A$。 -/)
  (hasProof := false) (latexEnv := "definition")]
def obsStage {n p : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (C : Matrix (Fin p) (Fin n) K) : ℕ → Submodule K (Fin n → K)
  | 0 => ⊥
  | i + 1 => rowSpace C ⊔ (obsStage A C i).map (Matrix.vecMulLinear A)

end Q1.ControlTheory.Observability
