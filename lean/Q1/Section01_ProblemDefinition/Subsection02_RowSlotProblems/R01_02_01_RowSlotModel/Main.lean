import Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.R01_02_01_RowSlotModel.Definitions

/-!
# 01.02.01 规定行模型

本条只含定义，`Definitions.lean` 给出 `RowSlotModel` 与 `RowSlotFamily`；`Main.lean` 只导出它。
没有 `Statements`、`Proofs` 或 `Internal` 文件，避免人为制造空模块。

* 01.02.01.1 — `RowSlotModel`：自由行块加上 `ValidRowBlock` 的合法性证明。
* 01.02.01.2 — `RowSlotFamily`：参数集 `Q` 及其有界/无界形状。

约定：`q<r0` 时 `q-r0` 被自然数减法截断为 0，但 `valid` 中的 `r0≤q` 排除了这种设计。
-/

-- 01.02.01.1 RowSlotModel · 01.02.01.2 RowSlotFamily
