import Mathlib

/-!
05.03.01 固定行模型：把 `H₀ = L₀N`、`H_{A,0} = L₀AN` 组装成
`W₀ = row [H₀  H_{A,0}]` 的矩阵形式。
-/

namespace Q1.Section05_FibreGeometry.Subsection03_FixedRows.FixedRowFibre

open Matrix

variable {K : Type*} [Field K]

/-- 把两个同型矩阵按列并排成 `k ⊕ k` 列的矩阵。 -/
def pairColumns {m k : Type*} (U V : Matrix m k K) : Matrix m (k ⊕ k) K :=
  fun i => Sum.elim (U i) (V i)

/-- **固定行模型**：`L₀ * [N  AN] = [L₀N  L₀AN]`，即 `W₀ = row [H₀ H_{A,0}]`。 -/
theorem pairColumns_mul {r0 n k : Type*} [Fintype r0] [Fintype n] [Fintype k]
    (L0 : Matrix r0 n K) (N : Matrix n k K) (A : Matrix n n K) :
    L0 * pairColumns N (A * N) = pairColumns (L0 * N) (L0 * (A * N)) := by
  ext i j
  rcases j with j | j <;>
    simp [pairColumns, Matrix.mul_apply]

end Q1.Section05_FibreGeometry.Subsection03_FixedRows.FixedRowFibre
