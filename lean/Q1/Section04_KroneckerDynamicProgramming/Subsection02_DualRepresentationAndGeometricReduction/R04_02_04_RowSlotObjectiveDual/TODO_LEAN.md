# 04.02.04 — Lean 迁移 TODO

- 状态：**partial**。
- 已形式化：指定可行空间的最少行槽数
  - `minRowCount_of_feasibleSpace`
  - `minRowCount_of_feasibleSpace_witness_iff`
  - `minRowCount_of_feasibleSpace_eq`
  - `minRowCount_eq_sectionDimension`（以 04.02.03 维数公式为假设的代数版本）
  - `minRowCount_eq_dualObjective`（对偶零化子维数恒等式）
  - `DualFeasiblePair`、`spaceOfDualPair`、`feasible_of_dualFeasiblePair`、`feasible_exists_iff_dualFeasiblePair` 与 `minRowCount_eq_dualObjective_of_dualFeasiblePair`（对偶可行对与可行空间的对应）
  - `spaceOfDualPair_dualAnnihilator`、`finrank_spaceOfDualPair` 与 `minRowCount_dualOptimization`（双零化子重建、维数公式与优化极值等价）
  - `globalMinRowCount`、`dualMaxDimension` 与 `globalMinRowCount_eq_dualMax`（有限维对偶模型中的整体最小行槽数公式）
- 尚未形式化：
  - 04.02.03 的核子丛表示与维数公式，使 `minRowCount_eq_sectionDimension` 可以从分裂型实例化；
  - Proposition 3.2 的子丛度数—秩最大化（对偶可行对、空间重建、维数恒等式与优化极值等价已可复用）；
  - Corollary 3.3 的有限维公式已给出；其在 04.02.03 子丛度数—秩记号下的解释与有界截断尚未迁移。
