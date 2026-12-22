import Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.R01_01_02_InputEncoding.Definitions
import Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.R01_01_02_InputEncoding.Statements
import Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.R01_01_02_InputEncoding.Proofs.Bounds
import Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.R01_01_02_InputEncoding.Proofs.InputScale
import Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.R01_01_02_InputEncoding.Internal.BitLength

/-!
# 01.01.02 输入编码与位长约定

## 阅读顺序
1. `Definitions.lean`：`bits`、`Bits`、输入尺度与成本记号。
2. `Statements.lean`：10 个位长比较目标的独立命题。
3. `Proofs/Bounds.lean`：各数据类型的 `Bits ≤ bits`。
4. `Proofs/InputScale.lean`：输入尺度比较。
5. `Internal/Bounds.lean`、`Internal/BitLength.lean`：位长界与辅助估计。

## 正文对应
* 01.01.02.1 — bitsInt, bitsRat, bitsMatrix, bitsMatrixInt, bitsFamily, bitsCommonDen, bitsPoly, bitsPolyInt
* 01.01.02.2 — BitsInt, BitsRat, BitsMatrix, BitsMatrixInt, BitsFamily, BitsCommonDen, BitsPoly, BitsPolyInt
* 01.01.02.3 — inputBits, inputMaxBits
* 01.01.02.4 — maxBits_le_sumBits 及各数据类型引理
* 01.01.02.5 — inputScaleBounds
* 01.01.02.6 — costAdd, costSub, costMul, costDiv

## 备注
- `maxBits_le_sumBits` 只汇总四类数据；其余类由各自的 `_le_` 引理覆盖。
- `costAdd` 等定义取具体尺度（`a+b`、`a*b`）；它们是成本接口的一种选取，换成其他算法界需要新增参数化接口。
-/
