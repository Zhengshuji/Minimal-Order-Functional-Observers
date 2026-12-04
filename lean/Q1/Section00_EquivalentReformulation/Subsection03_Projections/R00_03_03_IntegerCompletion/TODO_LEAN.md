# TODO_LEAN：00.03.03 整数补基与坐标变换位长

- 当前状态：**partial**
- 待补：消元程序的**整体迭代位界**（每步位长已界住，但 `k` 步复合需要 Bareiss 精确除法，
  即 Sylvester/Desnanot–Jacobi 的“表中元素 = 边界子式”恒等式）；整体位操作成本不形式化。
- 已形式化：
  - Cramer 分子/分母界、给定整数补基的坐标变换、清分母与有理补基、有序补基高度、
    扫描查询数与正确性规格（`BitLength.lean`）；
  - **Gram 行列式选行测试的消元细化**（`Elimination.lean`）：
    `dot`（内积与正定性）、`gsStep` / `proj`（一步消元投影，核 = `span {a0}`）、
    `linearIndependent_finSucc_iff_gs`（消元一步的充要条件）、
    `eliminateTestFn` / `eliminateTest` 与 `eliminateTest_spec`（消元测试 ↔ 线性无关）、
    `eliminateTest_iff_coordinateRowsIndependent`（与 Gram 行列式测试同解）、
    `eliminateTest_append_iff_notMem`、`scanEliminationCoordinateRows(_spec/_queries/_extends)`
    （消元测试驱动既有扫描框架）；
  - 合成：`exists_ordered_completion_of_elimination`（可执行消元证书替代抽象独立性假设）、
    `coordinate_change_of_elimination`（接上清分母 + Cramer 位长换基链，即
    `bounded_change_from_ordered_completion` / `integer_completion_coordinate_change`）；
  - 单步位长：`bitLenRat_sum_le`、`bitLenRat_dot_le`、`bitLenRat_pivot_le`、
    `bitLenRat_inv_le`、`bitLenRat_div_le`、`bitLenRat_gsStep_le`
    （内积与一次投影的坐标位长都是 `m`、输入位长的显式多项式）。
- 边界：与 00.03.02 一致，整体位操作成本不形式化；本条到存在性、元素位长界、查询数，
  以及消元单步（而非 `k` 步复合）的多项式位界。
