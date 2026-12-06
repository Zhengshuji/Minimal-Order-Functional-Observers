# TODO_LEAN：03.02.01 固定阶判定与多项式时间上界

- 状态：**partial**
- 未完成：
  1. 显式 Cramer 核基/零化子的**高度常数**（`D` 的存在性桥已由 `exists_chartPoly_rat` 接上，当前 `D` 仍是选择式）；
  2. 位长账本：矩阵增广与 Gram 方程的系数高度、总位成本。
- 为什么没有完成：现有 `exists_rat_rowPair_annihilator` 只给出“存在某个有理 `D`”，来自商空间选择；`exists_chartPoly_rat` 已把 `exists_rat_rowPair_annihilator` 的 `D` 接到 `chartPoly` 并验证求值；但 `D` 仍是选择式，不是从 `exists_chart_data_bounded` 的 Cramer 核基具体构造，且 `D`、右端、多项式系数的位长尚未接到一起。
- 需要的帮助（Lean 框架/方法）：
  - 提供“有理零空间基 → 零化子矩阵”的构造模板（Cramer/余子式 + 清分母）；
  - 提供 `exists_chart_data_bounded` 的补基输出到 `D` 的桥接接口；
  - 给出位长账本的统一模板（逐矩阵/逐多项式相加，最后取 max），避免手工追常数。
- 验收：`lake build ...R03_02_01...Main` 通过；实际 `D` 与位长声明有 `#print axioms`；文档 §3.2 与 registry 同步。

数学内容见 `docs/成果/03_参数化与复杂度/03.02_固定阶多项式判定/03.02.01_固定阶判定与多项式时间上界.md`。

## 对现有问题的回复

设实际行对堆叠矩阵为 M，并先固定欲表示的零化条件方向。若要 `ker D = range M`，在转置矩阵的核内取基向量作 D 的行。选秩阶非零子式，把每个自由坐标依次设成单位向量，主元块用伴随矩阵求解；乘同一非零主子式即可得到整数行。证明零化、自由块独立及行数等于余维，再由包含与维数相等得核等式。秩零、余维零也应返回对应尺寸的矩阵。将该 D 代入 `ChartEntries.lean` 的 `chartLhs_D_single`，用 `ChartLinearSystem.lean` 的 `fixed_order_charts_iff` 接判定；高度由参与的子式阶数和原矩阵清分母高度控制。
