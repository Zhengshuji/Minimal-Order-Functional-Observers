import Q1.Complexity.InputEncoding.Definitions
import Q1.LinearAlgebra.RowCore.Definitions

/-!
# 02.05.04 子空间路径：定义层

给定子空间 `W = row B_W` 的一个有理行基矩阵 `B_W`，定义其位长为该行基矩阵的
`bitsMatrix`。该量与所选行基有关，不是子空间的内在数值。
-/

namespace Q1.Complexity.Rational.Subspace

open Matrix
open Q1.Complexity.InputEncoding
open Q1.LinearAlgebra.RowCore

variable {t k : ℕ}

/-- 子空间行基的位长：`bits(W) := bits(B_W)`。 -/
@[blueprint "def.subspaceBits"
  (title := /-- 02.05.04 §3.1 子空间基的位长 -/)
  (statement := /-- 若子空间 $W=\operatorname{row}B_W$ 由一个有理行基矩阵 $B_W$ 给出，则定义 $\operatorname{bits}(W)=\operatorname{bits}(B_W)$；该量依赖所选行基。 -/)
  (hasProof := false) (latexEnv := "definition")]
def subspaceBits (B_W : Matrix (Fin t) (Fin k) ℚ) : ℕ :=
  bitsMatrix B_W

end Q1.Complexity.Rational.Subspace
