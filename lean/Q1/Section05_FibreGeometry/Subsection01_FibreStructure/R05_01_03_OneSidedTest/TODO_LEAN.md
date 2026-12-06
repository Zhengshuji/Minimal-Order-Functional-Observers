# TODO_LEAN：05.01.03 单边随机见证检验

- 状态：**partial**
- 未完成：结论 49/50，具体是：
  1. 固定尺寸 Sylvester 行列式的“公共根 ⇒ `det=0`”单向引理；
  2. 好系数下非零消元多项式与失败点计数；
  3. `sample_count_bound` 的概率/计数界。
- 为什么没有完成：本条需要有限网格上的 Schwartz–Zippel 型计数和“两阶段抽样”的概率并集界；当前 Lean 树没有现成的 Schwartz–Zippel/均匀有限概率框架，Sylvester 行列式也还没有以固定尺寸接口定义。
- 需要的帮助（Lean 框架/方法）：
  - 提供 Schwartz–Zippel 引理或等价的“非零多项式在有限网格上零点数 ≤ 次数 × 网格^{n-1}”接口；
  - 提供 `Polynomial` 系数向量到 Sylvester 矩阵的固定尺寸构造模板；
  - 若概率层过重，建议先做确定性计数版（失败数 ≤ ...），把均匀概率作为简单除法接上。
- 验收：`lake build ...R05_01_03...Main` 通过；`sample_count_bound` 有 `#print axioms`；文档 §3.2 与 registry 同步。

数学内容见 `docs/成果/05_纤维几何与规定行模型/05.01_纤维结构与谱判据/05.01.03_单边随机见证检验.md`。
