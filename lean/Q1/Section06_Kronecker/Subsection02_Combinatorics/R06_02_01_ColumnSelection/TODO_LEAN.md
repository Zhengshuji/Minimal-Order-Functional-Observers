# TODO_LEAN：06.02.01 固定分裂型的选列判据

- 状态：**partial**
- 未完成：**从实际右块截面标架构造归一化支撑关联和例外点（含无穷远）**，并把它们填入 `hcover`/`hexception`。
- 为什么没有完成：06.01.02 还没有提供具体的评价映射 `ev` 与标架；§3.1 的闭包论证尚未完成，因此无法把“实际支撑关联”与抽象合成定理的输入对齐。当前只有抽象 `W`/`dimensions` 接口。
- 需要的帮助（Lean 框架/方法）：
  - 06.01.02 给出 `pinnedSectionSpace` 的具体 `ev` 和标架，最好带“评价与商化交换”的引理；
  - 提供把“秩亏损列”转成 `exists_normalized_dependence` 支撑的接口；
  - 闭包/维数部分可先给条件定理（假设 `hcover`/`hexception` 已构造），不要阻塞组合层。
- 验收：`lake build ...R06_02_01...Main` 通过；最终全局声明有 `#print axioms`；文档 §3.2 与 registry 同步。

数学内容见 `docs/成果/06_Kronecker结构约化/06.02_组合判据与动态规划/06.02.01_固定分裂型的选列判据.md`。

## 对现有问题的回复

先从 06.02.02 `PinnedSections.lean` 的 `exists_pinned_section_frame` 取标架，从 `PolynomialRankProfile.lean` 的 `rightBlockSection_chart_overlap` 对齐两张图。固定支撑及非零枢轴，把相关系数除以该枢轴，另证所得规范化解可反向恢复相关性。用 `ker_pivotResidualLinear` 识别商化的核，用 `finrank_map_pivotResidual_add` 核算纤维维数。对每个支撑分别证明坏点包含在给定真闭集，有限频率之外另测倒数图的零点；再把覆盖和例外集证明交给 `global_of_bad_locus_polynomial`。点点存在独立选列仍缺一组同时有效的参数。

## 详细问题与期望帮助

**问题。** 纯组合/多项式部分已完成：`exists_coeff_at_point_iff_hall`、`exists_greatest_tight`、`global_independence_implies_pointwise_hall`、`global_of_bad_locus_polynomial`，以及 `exists_rational_full_rank_of_affine_incidences` 的抽象合成。缺的是实际右块截面标架：
- 06.01.02 的具体评价映射 `ev` 与 `pinnedSectionSpace` 标架；
- 把秩亏损列转成 `exists_normalized_dependence` 的支撑；
- 构造 `hcover`/`hexception` 所需的实际支撑关联与例外点（含无穷远）。

**期望帮助。** 希望 06.01.02 给出具体的 `ev` 和标架，并提供“评价与商化交换”的引理；再给出把实际列条件映射到抽象合成输入的目标签名。没有这些，组合层无法接实际矩阵。

## 针对详细问题的解答

将每个 e 的标架坐标化为同一参数类型的相应列块；在频率 x 得矩阵 `E x`。若商化由线性映射 π 给出，先对基列证明 `(π.comp (ev x)) v = π (ev x v)`，再按线性组合推广；这只解决交换性，另须证明 π 的核正是指定紧子空间。覆盖目标是对每个秩亏参数与频率，从非零核向量 v 取 `supp v` 和其中非零坐标 i，除以 vᵢ，得到第 i 坐标为 1 的关联点。无穷远用倒数图 0 处重复同一构造。`hcover` 只由此给出包含关系，关联投影是小维集还需证明，不能由归一化自动得到。
