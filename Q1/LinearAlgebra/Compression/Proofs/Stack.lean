import Architect
import Q1.LinearAlgebra.Compression.Statements
import Q1.LinearAlgebra.Compression.Internal.RankIdentity

/-! 02.01.01 §3.1 一般域秩恒等式。 -/

namespace Q1.LinearAlgebra.Compression

open Matrix

/-- 02.01.01.1：`rank [P; M] = rank P + rank (M N)`，`N` 的列张成 `ker P`。 -/
@[blueprint "compression.stack"
  (title := /-- 02.01.01 §3.1 秩恒等式 -/)
  (statement := /-- 对任意域上同宽矩阵 $P,M$，若 $N$ 的列张成 $\ker P$，则 $\operatorname{rank}[P;M]=\operatorname{rank}P+\operatorname{rank}(MN)$；不要求 $N$ 的列线性无关。 -/)
  (proof := /-- 先用堆叠映射的核的核–零度公式得到中间形式，再把 $M$ 在 $\ker P$ 上的像识别为 $(MN)$ 的像。 -/)
  (hasProof := true) (latexEnv := "lemma")]
theorem rank_fromRows_eq_rank_add_rank_mul {K : Type*} [Field K] {m n p r : Type*}
    [Fintype m] [Fintype n] [Fintype p] [Fintype r]
    (P : Matrix m n K) (M : Matrix p n K) (N : Matrix n r K)
    (hN : N.mulVecLin.range = P.mulVecLin.ker) :
    (Matrix.fromRows P M).rank = P.rank + (M * N).rank := by
  rw [rank_fromRows_add_map]
  congr 1
  have hrange : (M * N).mulVecLin.range =
      Submodule.map M.mulVecLin P.mulVecLin.ker := by
    rw [Matrix.mulVecLin_mul, LinearMap.range_comp, hN]
  have hrank : (M * N).rank = Module.finrank K ↥((M * N).mulVecLin.range) :=
    (Matrix.finrank_range_mulVecLin _).symm
  rw [hrank, hrange]

example : rank_fromRows_eq_rank_add_rank_mul_statement :=
  @rank_fromRows_eq_rank_add_rank_mul

end Q1.LinearAlgebra.Compression
