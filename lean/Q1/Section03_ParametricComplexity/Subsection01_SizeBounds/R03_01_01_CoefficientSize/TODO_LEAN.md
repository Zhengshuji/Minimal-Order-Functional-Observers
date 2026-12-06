# TODO_LEAN：03.01.01 系数规模界与显式规模核算

- 状态：**partial**
- 未完成：
  1. 把已有抽象位长界接到**实际整数系统**：核基与选行、固定阶系统、固定参数系统、零自由行；
  2. 最终常数与 `R03_01_01` 的统一输入位长定义对齐。
- 为什么没有完成：`ExplicitChartBounds.lean` 已有若干矩阵乘积界，但还没有把 `chartMatrix`、窗口移位、Gram 条目的实际展开矩阵逐个装配进去；极大子式枚举目前不是“全部子式遍历”，`H=L₀N`、`H_A=L₀AN` 的代入也尚未建模。
- 需要的帮助（Lean 框架/方法）：
  - 提供整数多项式矩阵展开的 Lean 模板：`Matrix.det` 的排列展开 + `MvPolynomial` 支撑/次数界；
  - 提供“有限子式枚举”的接口（`Finset` 枚举 + 每个子式的位长界），避免在证明里手写索引；
  - 需要把抽象界接到实际系统的桥；不把该桥写成显式假设。
- 验收：`lake build ...R03_01_01...Main` 通过；每条系统界有声明名与 `#print axioms`；registry 与文档 §3.2 同步。

数学内容见 `docs/成果/03_参数化与复杂度/03.01_规模界/03.01.01_系数规模界.md`。

## 对现有问题的回复

现可直接从 `MinorEnum.lean` 的 `windowZ_gramEntry_eq_sum_all_minors` 和 `PairAndGramBounds.lean` 的 `rational_fullMinorWindow_gram_bitLen_le` 接续，无需再写全子式枚举。先为实际图卡逐项给出到窗口行列索引的映射；对移位超出范围的条目证明为零，其余用系数等式重写。对 `H=L₀N`、`H_A=(L₀A)N` 分别展开矩阵乘积，记录每次内维数和输入高度，再把结果代入 `RatPencilInputModel.lean` 的左因子引理。最终分别实例化固定阶与固定参数的条目界，再取共同上界；零自由行用空索引的和为零单独验收。
