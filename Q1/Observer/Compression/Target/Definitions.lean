import Architect
import Q1.LinearAlgebra.RowCore.Definitions

/-!
# 02.02.02 目标空间坐标化：定义

目标行空间 `S = row (A N)`。
-/

namespace Q1.Observer.Compression

open Matrix
open Q1.LinearAlgebra.RowCore

variable {K : Type*} [Field K]

/-- 02.02.02.1：目标行空间 `S = row (A N)`。 -/
@[blueprint "def.targetRowSpace"
  (title := /-- 02.02.02 §3.1 目标行空间 -/)
  (statement := /-- 定义目标行空间 $S=\operatorname{row}(AN)$。 -/)
  (hasProof := false) (latexEnv := "definition")]
def targetRowSpace {n k : Type*} [Fintype n] [Fintype k]
    (N : Matrix n k K) (A : Matrix n n K) : Submodule K (k → K) :=
  rowSpace (A * N)

end Q1.Observer.Compression
