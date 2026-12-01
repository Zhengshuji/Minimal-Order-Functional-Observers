import Q1.Core.LinearAlgebra.RankIdentity

/-!
`Q1/B00_Common/Audit.lean`

00.01.01 的公理审计。本文件**不**被入口导入（避免每次构建打印审计），
由 `lake env lean Q1/B00_Common/Audit.lean` 单独运行。
允许集：`propext`、`Classical.choice`、`Quot.sound`。
-/

#print axioms Q1.Core.LinearAlgebra.rank_fromRows_eq_rank_add_rank_mul
#print axioms Q1.Core.LinearAlgebra.rank_fromRows_add_map
#print axioms Q1.Core.LinearAlgebra.finrank_range_prod
#print axioms Q1.Core.LinearAlgebra.range_mulVecLin_eq_ker_of_forall