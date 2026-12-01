import Q1.Core.LinearAlgebra.RankIdentity

/-!
`Q1/B00_Common/ClaimsCheck.lean`

00.01.01 的声明确认：每一行对应 `docs/Lean/Lean声明映射表` 表二。
本文件只做 `#check`，不含新证明。
-/

#check Q1.Core.LinearAlgebra.rank_fromRows_eq_rank_add_rank_mul
#check Q1.Core.LinearAlgebra.rank_fromRows_add_map
#check Q1.Core.LinearAlgebra.finrank_range_prod
#check Q1.Core.LinearAlgebra.range_mulVecLin_eq_ker_of_forall