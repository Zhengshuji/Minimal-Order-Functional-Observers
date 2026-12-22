import Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.R01_02_03_MonotonicityAndBinarySearch.Definitions
import Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.R01_02_03_MonotonicityAndBinarySearch.Statements
import Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.R01_02_03_MonotonicityAndBinarySearch.Proofs.Monotonicity
import Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.R01_02_03_MonotonicityAndBinarySearch.Proofs.BinarySearch
import Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.R01_02_03_MonotonicityAndBinarySearch.Internal.SearchUpperBound

/-!
# 01.02.03 行槽可行行数的单调性与二分优化

## 阅读顺序
1. `Definitions.lean`：补零、二分步、窗口搜索与 `binarySearchMINDEC`。
2. `Statements.lean`：7 个正文目标的独立命题。
3. `Proofs/Monotonicity.lean`：零自由行、单调性、饱和性与上射线。
4. `Proofs/BinarySearch.lean`：二分搜索的完备性、最小性与调用次数界。
5. `Internal/`：单调性、二分搜索上界和搜索过程的辅助引理。

## 正文对应
* 01.02.03.1 — DEC_zeroFree
* 01.02.03.2 — DEC_succ
* 01.02.03.3 — DEC_saturation
* 01.02.03.4 — slot_feasibleSet_eq_upperRay, slot_feasibleSet_eq_upperRay_qMin
* 01.02.03.5 — binarySearchMINDEC, binarySearchMINDEC_spec, boundedBinarySearch_spec

## 备注
- Lean 窗口以自然数 `lo,hi` 表示；原文整数窗口（可能含负下界）到自然数窗口的转换尚未编码。
- `none` 对应原文的 $+\infty$；调用次数界用 `Nat.clog 2 (hi-lo+1)+1` 记录。
-/
