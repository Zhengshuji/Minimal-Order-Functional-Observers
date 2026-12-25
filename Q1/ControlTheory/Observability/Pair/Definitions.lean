import Mathlib
import Q1.LinearAlgebra.RowCore.Definitions

/-!
# 可观测空间与公共行对映射（定义层）

只包含定义：`observableSpace`/`observableStage`、公共行对映射 `observablePair`，
以及矩阵数据的 `matrixObservable`、`matrixObservablePairs`。
证明放在 `Q1.ControlTheory.Observability.Maximal`，这样陈述的导入闭包中
不会出现实现与证明模块。
-/

namespace Q1.ControlTheory.Observability.Maximal

open Module
open Q1.LinearAlgebra.RowCore

variable {K E F : Type*} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup F] [Module K F]

/-- 可观测子空间：所有迭代像的上确界。 -/
def observableSpace (A : End K E) (C : Submodule K E) : Submodule K E :=
  ⨆ i : ℕ, C.map (A ^ i : End K E)

/-- 公共行对映射 `ρ(x) = (f x, f (A x))`。 -/
def observablePair (A : End K E) (f : E →ₗ[K] F) : E →ₗ[K] F × F :=
  f.prod (f.comp A)

/-- 矩阵数据的可观测行空间。 -/
def matrixObservable {p n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (Cy : Matrix (Fin p) (Fin n) K) : Submodule K (Fin n → K) :=
  observableSpace (Matrix.vecMulLinear A) (rowSpace Cy)

/-- 矩阵数据的最大可行行对空间候选：可观测空间在行对映射下的像。 -/
def matrixObservablePairs {p n k : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (Cy : Matrix (Fin p) (Fin n) K) (N : Matrix (Fin n) (Fin k) K) :
    Submodule K ((Fin k → K) × (Fin k → K)) :=
  (matrixObservable A Cy).map (observablePair (Matrix.vecMulLinear A) (Matrix.vecMulLinear N))

/-- 有限观测滤过：`O₀=0`，`O_{i+1}=C ⊔ A(O_i)`。 -/
def observableStage (A : End K E) (C : Submodule K E) : ℕ → Submodule K E
  | 0 => ⊥
  | i + 1 => C ⊔ (observableStage A C i).map A

end Q1.ControlTheory.Observability.Maximal
