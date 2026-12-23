import Architect
import Mathlib
namespace Q1.LinearAlgebra.RowCore

open Module

variable {K : Type*} [Field K]
variable {m n m₁ m₂ : Type*}
/-- 行空间：矩阵各行张成的子空间。 -/
@[blueprint "def.rowSpace"
  (title := /-- 01.01.01 §3.1 行空间 -/)
  (statement := /-- 域 $K$ 上，$\operatorname{row}M$ 为所有行在 $K^n$ 中张成的子空间。 -/)
  (hasProof := false) (latexEnv := "definition")]
def rowSpace (M : Matrix m n K) : Submodule K (n → K) :=
  Submodule.span K (Set.range (fun i : m => M i))

end Q1.LinearAlgebra.RowCore
