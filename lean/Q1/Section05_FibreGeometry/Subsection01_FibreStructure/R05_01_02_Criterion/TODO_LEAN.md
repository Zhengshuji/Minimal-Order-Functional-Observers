# TODO_LEAN：05.01.02 纤维上的 gcd 判据

- 状态：**partial**
- 未完成：结论 48 的**无条件见证位长与提升**，核心是把 `gcd 为单位 ⇒ 存在清分母恒等式`（`exists_clear_identity`）实例化到 `ℚ`。
- 为什么没有完成：在 `FractionRing (MvPolynomial σ ℚ)` 上做该实例化会触发 whnf 超时（Lean 性能问题，不是数学缺口）。已有 `exists_witness_bitlength_of_clear_identity`，只差这个实例化。
- 已尝试（2026-12-06）：`lake env lean` 单文件曾通过；但 `lake build` 在 `set_option maxHeartbeats 10000000` 下仍于 **1227s** 发生 `whnf` 超时，说明单纯提高心跳不可行。
- 需要的帮助（Lean 框架/方法）：
  - 提供避开 `FractionRing` 的路线：直接在 `MvPolynomial` 上用 Bézout + 清分母，或用 `Polynomial` 的局部化 API；
  - 或提供控制 whnf/实例透明度的 Lean 方法（`set_option`、局部 `irreducible` 包装、`IsFractionRing` 的轻量接口）；
  - 不接受把 `exists_clear_identity` 降级为公理；需要能通过 `lake build` 的替代证明路线。
  - 需要具体的 Lean 性能建议：如何在 `FractionRing (MvPolynomial σ ℚ)` 上避免 `whnf` 展开（局部 `irreducible`/`opaque` 包装、`IsFractionRing` 轻量接口、或改成先在一元 `Polynomial` 上做 Bézout 再逐系数提升）。
- 验收：`lake build ...R05_01_02...Main` 通过；位长声明有 `#print axioms`；文档 §3.2 与 registry 同步。

数学内容见 `docs/成果/05_纤维几何与规定行模型/05.01_纤维结构与谱判据/05.01.02_纤维上的gcd判据.md`。

## 对现有问题的回复

将 `R := MvPolynomial σ ℚ` 与 `K := FractionRing R` 固定在一个小节，只在 `K[X]` 上做一元 Bézout。把每个 Bézout 系数多项式的有限个系数写为分式，对所有分母取积 b，并证明 b 非零。逐系数提升得到 `R[X]` 中的恒等式，等式可经系数环到分式域的单射验证。避免直接对整条矩阵/多项式塔 `simp`，将常数映射、乘积清分母和 map 的单射各自封成小引理。先用两个一元多项式测试，再泛化有限族并代入 `exists_witness_bitlength_of_clear_identity`。多元系数环本身不能直接套 PID 的 Bézout。

## 详细问题与期望帮助

**问题。** 数学部分已完整；唯一缺口是把 `exists_clear_identity` 实例化到 `ℚ`。构造 `RatClear.lean` 后，单文件 `lake env lean` 曾返回 0，但完整 `lake build` 在 `set_option maxHeartbeats 10000000` 下仍于 **1227s** 触发 `whnf` 超时。问题集中在 `FractionRing (MvPolynomial σ ℚ)` 的展开，不是心跳设小。

**期望帮助。** 希望得到具体的 Lean 性能绕法：
1. 不用 `FractionRing`，先在一元 `Polynomial (MvPolynomial σ ℚ)` 上做 Bézout，再逐系数清分母并提升；
2. 或提供 `IsFractionRing` 的轻量局部化接口/`opaque` 包装，使 `exists_clear_identity` 的实例化不展开整条分式域塔；
3. 或给出 Mathlib 中已有的“多项式环上 gcd 为单位 ⇒ 存在清分母恒等式”实现。

**不要的替代。** 不接受把 `exists_clear_identity` 降级为公理；目标仍是让 `lake build` 通过。
