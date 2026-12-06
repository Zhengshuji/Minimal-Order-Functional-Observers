# TODO_LEAN：05.01.03 单边随机见证检验

- 状态：**partial**
- 未完成：结论 49/50，具体是：
  1. 好系数下非零消元多项式与失败点计数；
  2. `sample_count_bound` 的概率/计数界。
- 为什么没有完成：本条需要有限网格上的 Schwartz–Zippel 型计数和“两阶段抽样”的概率并集界；当前 Lean 树没有现成的 Schwartz–Zippel/均匀有限概率框架，Sylvester 行列式也还没有以固定尺寸接口定义。
- 需要的帮助（Lean 框架/方法）：
  - 提供 Schwartz–Zippel 引理或等价的“非零多项式在有限网格上零点数 ≤ 次数 × 网格^{n-1}”接口；
  - 提供 `Polynomial` 系数向量到 Sylvester 矩阵的固定尺寸构造模板；
  - 若概率层过重，建议先做确定性计数版（失败数 ≤ ...），把均匀概率作为简单除法接上。
- 验收：`lake build ...R05_01_03...Main` 通过；`sample_count_bound` 有 `#print axioms`；文档 §3.2 与 registry 同步。

数学内容见 `docs/成果/05_纤维几何与规定行模型/05.01_纤维结构与谱判据/05.01.03_单边随机见证检验.md`。

## 对现有问题的回复

固定 Sylvester 尺寸后，在公共根 α 处用幂向量 `(1,α,… )` 消去移位系数行；首坐标为 1 给出非零核向量，从而行列式为零。逆向使用行列式时另验首项和次数降落。计数按最后一个变量归纳：把非零最高次系数的零点归入坏底点，其余每根纤维用一元根数界。有限非空网格上直接用坏点数除以网格基数。两阶段分别界第一阶段失败数及每个好第一阶段点的第二阶段坏纤维数，再相加；重复试验取乘方需明确独立抽样。最后用 `accept_sound` 接回单边正确性。

## 详细问题与期望帮助

**问题。** 只有 `accept_sound` 起点。结论 49/50 需要：
- 固定尺寸 Sylvester 矩阵，公共根 `α` 给出非零核向量 `(1,α,…)`，从而 `det=0`；
- 好系数下非零消元多项式与失败点计数；
- `sample_count_bound` 的有限网格/Schwartz–Zippel 型界。

固定尺寸 resultant 的“公共根 ⇒ 零”已在同域与扩域完成；当前缺的是好系数下的非零消元多项式、失败点计数和 Schwartz–Zippel 型网格界。

**期望帮助。** 需要：
1. `sylvesterMatrix` 的固定尺寸定义及 `det=0` 单向引理；
2. Schwartz–Zippel 或等价的有限网格零点计数引理（含次数/网格大小假设）；
3. 两阶段抽样的计数接口；若概率层过重，可先做确定性计数版再除网格基数。

## 针对详细问题的解答

下面的例子已在本仓库 `lake env lean --stdin` 下通过。`Polynomial.sylvester f g m n` 已提供固定尺寸矩阵；零阶空矩阵行列式为 1，代码中的非零尺寸条件有实质作用。

```lean
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.MvPolynomial.SchwartzZippel

example {K : Type*} [Field K] (f g : Polynomial K) (m n : ℕ)
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) (h : m ≠ 0 ∨ n ≠ 0)
    (a : K) (ha : f.eval a = 0) (hb : g.eval a = 0) :
    f.resultant g m n = 0 := by
  obtain ⟨p, q, _, _, he⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant f g hf hg h
  simpa [ha, hb] using (congrArg (Polynomial.eval a) he).symm

#check MvPolynomial.schwartz_zippel_totalDegree
```

对扩域公共根，先把 f,g 映到扩域，应用同一引理，再用 `resultant_map_map` 和域嵌入的单射性返回。网格引理直接给出 `ℚ≥0` 上的比例界。取非空 S 后才交叉相乘。两阶段使用 `bad.card ≤ bad₁.card * grid₂.card + good₁.card * B₂`，其中 B₂ 要对每个好第一阶段点统一成立。

**附加尝试（未通过）。** 为 Lemma 1 试证辅助命题 `exists_forall_linearMap_ne_zero`：有限多个非零线性泛函存在共同非零点。用 `Finset` 归纳时卡在两处：
1. `rcases Finset.mem_insert.mp hi with rfl | hi` 会替换掉 `a`，后续仍引用 `a` 导致 unknown identifier；
2. `map_add`/`map_smul`/`smul_eq_mul` 的化简在 `v + t • w` 上未闭合。
需要一个标准的“有限个真超平面不覆盖”模板，或 `LinearMap` 避核引理。

**补充（2026-12-06）。** 改用 subst i 避免  被清除后，	 * f i w = - f i v 的 linarith 与 htbad 分支仍未闭合；该辅助引理尚未通过。
