# TODO_LEAN：06.03.02 三种阶数约定

- 状态：**partial**
- 未完成：唯一缺口是 **hDims 前提**：把原始实例代入有理压缩数据，并由 06.01.02、06.02.01 证明 DP 可达表恰为实际可行维数。
- 为什么没有完成：当前 Lean 只有抽象 `W` 与 `dimensions` 接口，没有“DP 可达维数 = 实际可达维数”的桥；06.01.02 的核丛约化与 06.02.01 的实际标架尚未接入。
- 需要的帮助（Lean 框架/方法）：
  - 同 06.03.01：先给 `ReachableDimensions` 谓词和两侧包含关系；
  - 提供从 `pinnedSectionSpace` 到 DP 表维数的映射接口；
  - 需要实际的几何桥；不把 `hDims` 作为显式假设来降低结论。
- 验收：`lake build ...R06_03_02...Main` 通过；hDims 相关声明有 `#print axioms`；文档 §3.2 与 registry 同步。

## 对现有问题的回复

直接复用 06.03.01 对同一输入、同一可行模型证明的维数集合等式。对每种阶数约定单独展开秩守卫，先将表内成员变成实际子空间，再用 `pinned_lift_iff` 和 `slot_matrix_iff` 转成矩阵；逆向从矩阵取像并按相同守卫回填。独立行要求秩等于行数，允许冗余行时只需对应上界，不能互换。用零行、零秩和恰满秩三个边界核对 `accepts_reachable_iff_has_bounded_matrix` 的量词及维数范围。

## 详细问题与期望帮助

**问题。** 矩阵层已完成：`exists_fromRows_basis_of_le`、`slot_matrix_iff`、`output_independent_subspace_iff`、`accepts_iff_has_matrix`，以及给定准确可达维数表时的 `q≤n` 截断。唯一缺口是 `hDims`：把原始实例代入有理压缩数据，并由 06.01.02、06.02.01 证明 DP 可达表恰为实际可达维数。

**期望帮助。** 需要 06.03.01 的 `ReachableDimensions` 定义与两侧包含关系；对三种阶数约定分别展开秩守卫，用 `pinned_lift_iff`、`slot_matrix_iff` 把表成员转成矩阵，再从矩阵取像回填。请给出 `hDims` 的目标签名。

**不要的替代。** 不把 `hDims` 作为显式假设。

## 针对详细问题的解答

`accepts_reachable_iff_has_bounded_matrix` 要求的精确接口是 `∀ w, w ∈ dimensions ↔ ∃ W, feasible W ∧ rowSpace (L₀ * M) ≤ W ∧ W ≤ rowSpace M ∧ finrank K ↥W = w`。取 dimensions 为实际 cfg 的 `allDimensions cfg sourceSize`，用 06.03.01 的双向定理直接传参。另一个独立前提是 `rowSpace Cy ≤ (Matrix.vecMulLinear M).ker`，需从压缩构造证明。三种约定的差异由 `acceptsDimension` 的秩参数承担；如果 feasible 随模型改变，就要对相应 feasible 重新验证这条 iff。
