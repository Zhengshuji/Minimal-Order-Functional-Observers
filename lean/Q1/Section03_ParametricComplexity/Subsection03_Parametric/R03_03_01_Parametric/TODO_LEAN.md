# TODO_LEAN：03.03.01 固定参数判定与 FPT 上界

- 状态：**partial**
- 未完成：
  1. `chartMatrix`、`chartCompatible`、`chartFormula` 的显式定义；
  2. `chart_sat_iff_dec`：`DEC` 与“早接受或存在图卡/参数点满足公式”的等价；
  3. 图卡数与每支代价的 FPT 上界装配。
- 为什么没有完成：`ChartIndex` 只是结构索引，没有公式语法和编码；要证 `chart_sat_iff_dec` 必须先把图卡方程组写成存在实数公式，并定义其满足关系。当前 Lean 树没有这层公式 AST/编码。
- 需要的帮助（Lean 框架/方法）：
  - 建议给出一个最小的 `ChartFormula` AST（变量、线性式、秩/Gram 条件）+ `Satisfies` 语义；
  - 或提供把 `MvPolynomial` 方程组编码为 `∃ x, ...` 的模板；
  - 需要 Renegar 型实代数判定后端的成本接口；短期可把它作为显式假设，只证归约正确性。
- 验收：`lake build ...R03_03_01...Main` 通过；`chart_sat_iff_dec` 与上界声明有 `#print axioms`；文档 §3.2 与 registry 同步。

数学内容见 `docs/成果/03_参数化与复杂度/03.03_参数化与存在论/03.03.01_固定参数判定与 FPT 上界.md`。

## 对现有问题的回复

先在单张 `ChartIndex` 上固定坐标类型，把枢轴块填单位阵、自由块填变量。复用 03.02.01 的 `chartPoly_eval` 验证每个条目的赋值。公式原子可取整数多项式等零及不等零，秩至多 r 用所有 (r+1) 阶子式为零，秩至少 r 用某个 r 阶子式非零。先证单图卡的赋值 ↔ 兼容矩阵，再用图卡覆盖和早接受分支拼成 `chart_sat_iff_dec`。逻辑等价证明后另算分支数、单公式编码大小与后端成本；检查输入规模的指数是否独立于参数，才能称作 FPT。
