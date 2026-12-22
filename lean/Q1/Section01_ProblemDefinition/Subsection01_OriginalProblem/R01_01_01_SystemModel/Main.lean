import Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.R01_01_01_SystemModel.Definitions
import Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.R01_01_01_SystemModel.Statements
import Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.R01_01_01_SystemModel.Proofs.ComplexRank
import Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.R01_01_01_SystemModel.Proofs.Observability

/-!
# 01.01.01 系统模型与可行设计

## 阅读顺序
1. `Definitions.lean`：`SystemData`、两条秩条件、可行行数、阶谱、可观测性。
2. `Statements.lean`：7 个正文目标的独立命题。
3. `Proofs/ComplexRank.lean`：两条秩条件与复化矩阵的关系。
4. `Proofs/Observability.lean`：功能可观测性的可行扩充与阶/行数关系。
5. `Internal/`：行空间、可行性、可观测性的辅助引理。

## 正文对应
* 01.01.01.1 — SystemData, rowBlock, ValidRows, ValidRowBlock
* 01.01.01.2 — rankConditionA, rankConditionB, rankConditionA_iff_complex, rankConditionB_iff_complex
* 01.01.01.3 — Feasible, FeasibleFree, feasibleRowCounts, qMin
* 01.01.01.4 — BoundedWindow
* 01.01.01.5 — ord, orderSpectrum
* 01.01.01.6 — observableRowSpace, observableDim, functionalObservable
* 01.01.01.7 — exists_validRowBlock_of_functionalObservable, exists_feasibleFree_of_functionalObservable, exists_feasible_of_functionalObservable
* 01.01.01.8 — ord_le_rowCount, ord_eq_rowCount_iff

## 备注
- §3.7 的行空间等式由 `exists_validRowBlock_of_functionalObservable` 承担；其余两个存在性定理只保留可行性。
- 阶与行数定理在 Lean 中对任意实矩阵成立，不要求可行性（强于正文的可行设计表述）。
-/
