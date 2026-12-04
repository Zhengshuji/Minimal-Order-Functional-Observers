import Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.R03_01_01_CoefficientSize.RatPencilRational
import Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.R03_01_01_CoefficientSize.RatPencil
import Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.R03_01_01_CoefficientSize.WindowModel
import Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.R03_01_01_CoefficientSize.MinorLambdaCoeff
import Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.R03_01_01_CoefficientSize.Beta
import Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.R03_01_01_CoefficientSize.GramBitLength
import Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.R03_01_01_CoefficientSize.InputDerivedBitLength
import Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.R03_01_01_CoefficientSize.MinorShape

/-!
`Q1/Section03_ParametricComplexity/Subsection01_SizeBounds/R03_01_01_CoefficientSize/Main.lean`

01.01.10 的入口：Bareiss 基础、位长算术与 Gram 矩阵元素的系数规模界，
以及结论 20(1) 的输入派生有理数据位长（结论 28 的核基/行基/零化子部分），
以及结论 20(2) 的极大子式次数与单项式计数（`MinorShape`：
变量铅笔的极大子式齐次 `ω` 次、support 基数 `≤ ω!·2^ω`）。
-/
