import Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.R01_02_02_ProblemDecomposition.Definitions
import Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.R01_02_02_ProblemDecomposition.Statements
import Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.R01_02_02_ProblemDecomposition.Proofs.Equivalence

/-!
# 01.02.02 判定、优化与构造问题

## 阅读顺序
1. `Definitions.lean`：`DEC`、`MINDEC`、`OPT`、`FIND`、`FIND_min`、`MINFIND`。
2. `Statements.lean`：3 个正文目标的独立命题。
3. `Proofs/Equivalence.lean`：最小可行行数、最小阶与 OPT+FIND 的正确性。
4. `Internal/Equivalence.lean`：支撑上述证明的辅助引理。

## 正文对应
* 01.02.02.1 — DEC
* 01.02.02.2 — MINDEC
* 01.02.02.3 — OPT
* 01.02.02.4 — FIND
* 01.02.02.5 — FIND_min
* 01.02.02.6 — MINFIND
* 01.02.02.7 — OPT_eq_MINDEC
* 01.02.02.8 — OPT_FIND_correct, OPT_FIND_correct_top

## 备注
- Lean 的 `MINFIND D : Prop` 是存在性命题 `∃ q R, FIND_min D q R`，不是返回 `(q,R)` 的构造问题规格；`FIND_min` 是最优解关系。
- `OPT_FIND_correct` 覆盖有限最优值分支，`OPT_FIND_correct_top` 覆盖无可行解分支；算法/输出符号未编码。
-/
