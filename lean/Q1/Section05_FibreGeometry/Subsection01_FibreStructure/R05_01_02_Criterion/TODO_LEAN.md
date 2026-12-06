# TODO_LEAN：05.01.02 纤维上的 gcd 判据

- 状态：**partial**
- 未完成：结论 48 的**无条件见证位长与提升**，核心是把 `gcd 为单位 ⇒ 存在清分母恒等式`（`exists_clear_identity`）实例化到 `ℚ`。
- 为什么没有完成：在 `FractionRing (MvPolynomial σ ℚ)` 上做该实例化会触发 whnf 超时（Lean 性能问题，不是数学缺口）。已有 `exists_witness_bitlength_of_clear_identity`，只差这个实例化。
- 需要的帮助（Lean 框架/方法）：
  - 提供避开 `FractionRing` 的路线：直接在 `MvPolynomial` 上用 Bézout + 清分母，或用 `Polynomial` 的局部化 API；
  - 或提供控制 whnf/实例透明度的 Lean 方法（`set_option`、局部 `irreducible` 包装、`IsFractionRing` 的轻量接口）；
  - 若短期无解，建议把 `exists_clear_identity` 作为显式接口/公理，并把“实例化超时”记录为已知性能缺口。
- 验收：`lake build ...R05_01_02...Main` 通过；位长声明有 `#print axioms`；文档 §3.2 与 registry 同步。

数学内容见 `docs/成果/05_纤维几何与规定行模型/05.01_纤维结构与谱判据/05.01.02_纤维上的gcd判据.md`。
