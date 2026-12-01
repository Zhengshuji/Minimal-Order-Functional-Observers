import Q1.Compression.R00_01_01_RankIdentity.Main

/-!
`Q1.Compression.Audit`：分支级公理审计。不被入口导入，单独运行：
`lake env lean Q1/Compression/Audit.lean`。
允许集：`propext`、`Classical.choice`、`Quot.sound`。
-/

#print axioms Q1.Compression.RankIdentity.rank_fromRows_eq_rank_add_rank_mul
#print axioms Q1.Compression.RankIdentity.rank_fromRows_add_map
#print axioms Q1.Compression.RankIdentity.finrank_range_prod
#print axioms Q1.Compression.RankIdentity.range_mulVecLin_eq_ker_of_forall
