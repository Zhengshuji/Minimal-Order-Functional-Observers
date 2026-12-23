import Q1.LinearAlgebra.Compression.Statements
import Q1.Tools.LinearAlgebra.Subsection01_Compression.RankIdentity.Main

/-! 02.01.01 §3.1 一般域秩恒等式。 -/

namespace Q1.LinearAlgebra.Compression

open Matrix

/-- 02.01.01.1：`rank [P; M] = rank P + rank (M N)`，`N` 的列张成 `ker P`。 -/
theorem rank_fromRows_eq_rank_add_rank_mul {K : Type*} [Field K] {m n p r : Type*}
    [Fintype m] [Fintype n] [Fintype p] [Fintype r]
    (P : Matrix m n K) (M : Matrix p n K) (N : Matrix n r K)
    (hN : N.mulVecLin.range = P.mulVecLin.ker) :
    (Matrix.fromRows P M).rank = P.rank + (M * N).rank :=
  Q1.Tools.LinearAlgebra.Subsection01_Compression.RankIdentity.rank_fromRows_eq_rank_add_rank_mul
    P M N hN

example : rank_fromRows_eq_rank_add_rank_mul_statement :=
  @rank_fromRows_eq_rank_add_rank_mul

end Q1.LinearAlgebra.Compression
