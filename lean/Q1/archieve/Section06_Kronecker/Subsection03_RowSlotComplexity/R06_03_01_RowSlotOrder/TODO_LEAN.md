# TODO_LEAN：06.03.01 行槽模型的最小阶

- 状态：**partial**
- 未完成：**hDims 几何桥**：证明数值 DP 的可达维数恰为原始实例实际可达的维数。
- 为什么没有完成：DP 只接受抽象 `dimensions`/`W` 接口；06.01.02 的核丛约化和 06.02.01 的实际标架尚未接入，缺少“DP 可达 = 实际可行”的桥。
- 需要的帮助（Lean 框架/方法）：
  - 06.01.02 给出具体的核丛/评价映射接口；
  - 06.02.01 给出实际标架到 DP 表的维数映射；
  - `ReachableDimension` 定义已放在 `ReachableDimension.lean`；剩余是分别证 DP ⊆ 实际、实际 ⊆ DP。
- 验收：`lake build ...R06_03_01...Main` 通过；`hDims` 桥声明有 `#print axioms`；文档 §3.2 与 registry 同步。

## 对现有问题的回复

把 `hDims` 分解成逐个维数 w 的双向证明。实际见证 → 表成员：取右块分裂次数，证明预算和每个前缀测试，再由 `mem_allDimensions_iff` 放入表。表成员 → 实际见证：取合法次数列，用同时选列定理构造标架，经右块还原得到原始可行子空间，并验证 `w = sourceSize − (Σeᵢ + j)`；自然数减法前先证被减数足够大。最后用集合外延合并两向，再代入 `finiteSlotOpt_spec`。空次数列和零维像应走同一规格。

## 详细问题与期望帮助

**问题。** 给定可达维数/合法次数表时，`finiteSlotOpt_spec` 已验证；缺的是 `hDims` 几何桥：证明 DP 可达维数恰为原始实例实际可达的维数。当前 Lean 只有抽象 `W`/`dimensions` 接口，06.01.02 的核丛约化和 06.02.01 的实际标架尚未接入。

**期望帮助。** 希望先定义一个显式 `ReachableDimensions` 谓词，再分别证明：
- DP 表成员 → 实际可行子空间（用 06.02.01 的选列/标架）；
- 实际可行子空间 → DP 表成员（用 06.01.02 的核丛约化）。
如果已有 `mem_allDimensions_iff` 的实例化目标，请给出具体签名。

## 针对详细问题的解答

与现有签名对齐，定义 `ReachableDimension w := ∃ W, feasible W ∧ rowSpace (L₀ * M) ≤ W ∧ W ≤ rowSpace M ∧ finrank K ↥W = w`。`mem_allDimensions_iff cfg sourceSize w` 的右边依次给 `degrees.length ≤ cfg.maxCount`、`ReadbackOK cfg degrees`、`sourceSize - (degrees.sum + degrees.length) = w`。因此两个中间引理可直接以这个三元合取为输入/输出：正向从同一列组构造 W 并以最后的等式改写，逆向从实际 W 提取 degrees、返回两条约束及维数等式。最后用 `rw [mem_allDimensions_iff]` 拼成 iff；这两条引理都需以实际压缩矩阵和判据实例化。
