# TODO_LEAN：00.01.02 压缩判据（代数与谱形式）

- 状态：**partial**
- 未完成：
  1. **Claim 5（gcd 判据）**：`ω≥1` 且 `(5a)` 下，
     `(5b)` ↔ 全部 `ω` 阶子式在 `K` 中无公共零点；
     代数闭域上 ↔ 这些子式的 `gcd` 为非零常数。
  2. **Corollary 3**：Claim 5 的代数闭域 gcd 形式。
- 已完成：Claim 1–4、Proposition 2 的四个合取项（`compression_criterion`）、Corollary 1–2 均已形式化。
- 为什么没有完成：现有 Lean 只做到“逐点秩条件”`rawSpectral_iff_compressed` 与“秩相等”`claim4_rank_eq`；还没有把秩降与“全部 `ω` 阶子式有公共零点”互译，也没有把公共零点与 `Polynomial.gcd` 常数性互译。Claim 5 需要：
  - `Matrix.rank P < ω` ↔ 所有 `ω×ω` 子式为 0 的有限子式判据；
  - 子式族作为 `K[λ]` 多项式，公共零点 ↔ `gcd` 非常数；
  - 代数闭域上非常数多项式有根。
- 需要的帮助（Lean 框架/方法）：
  - `Matrix.rank_lt_iff` / 极大子式与秩的现成接口；
  - `Polynomial.gcd_eq_one_iff`、`Polynomial.exists_root`（`IsAlgClosed`）的组合模板；
  - 若要从 `P(λ)=(λI-F)H` 直接推，需要 `Matrix.det` 子式与 `rank` 的桥。
- 验收：`lake build ...R00_01_02_CompressionCriterion.Main` 通过；Claim 5/Cor 3 声明有 `#print axioms`；00.01.02 表与 registry 同步。

数学内容见 `docs/成果/00_原始问题的等价变形/00.01_压缩空间与秩恒等式/00.01.02_压缩判据（代数与谱形式）.md`。
