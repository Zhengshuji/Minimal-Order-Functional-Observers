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
  - 需要 Renegar 型实代数判定后端的实际成本接口，不能只以显式假设收尾。
- 验收：`lake build ...R03_03_01...Main` 通过；`chart_sat_iff_dec` 与上界声明有 `#print axioms`；文档 §3.2 与 registry 同步。

数学内容见 `docs/成果/03_参数化与复杂度/03.03_参数化与存在论/03.03.01_固定参数判定与 FPT 上界.md`。

## 对现有问题的回复

先在单张 `ChartIndex` 上固定坐标类型，把枢轴块填单位阵、自由块填变量。复用 03.02.01 的 `chartPoly_eval` 验证每个条目的赋值。公式原子可取整数多项式等零及不等零，秩至多 r 用所有 (r+1) 阶子式为零，秩至少 r 用某个 r 阶子式非零。先证单图卡的赋值 ↔ 兼容矩阵，再用图卡覆盖和早接受分支拼成 `chart_sat_iff_dec`。逻辑等价证明后另算分支数、单公式编码大小与后端成本；检查输入规模的指数是否独立于参数，才能称作 FPT。

## 详细问题与期望帮助

**问题。** 目前只有 `ChartIndex` 结构及其基本界；没有公式语法，也没有 `chartMatrix`/`chartCompatible`/`chartFormula` 的显式定义。`chart_sat_iff_dec` 需要先把图卡的方程写成存在实数公式（变量 `X,G,x`，秩条件用子式，Gram 条件用多项式），而当前 Lean 树没有这层 AST/编码。

**期望帮助。** 希望给出一个最小 `ChartFormula` 设计，例如：
- 原子：`eqZero p`、`neZero p`、`rankLe r`、`rankGe r`；
- 组合：`and`、`or`、`exists`；
- 语义 `Satisfies : ChartFormula → (X,G,x) → Prop`；
- 编码函数 `encode : ChartFormula → String/List` 及长度界。

并说明如何用 03.02.01 的 `chartPoly_eval` 把单张图卡的赋值接到 `chartMatrix`。如果已有 Mathlib 的实代数公式/半代数集接口，请给出具体模块和用法。

**验收。** `chart_sat_iff_dec` 的陈述要显式写出早接受分支与图卡析取；不要只证一个“抽象满足关系”。

## 针对详细问题的解答

可把存在量词放在外层：`Atom ν := eqZero (MvPolynomial ν ℚ) | neZero ...`，`Formula ν := atom | all (List ...) | any (List ...)`（递归定义也可用二元 and/or 加 true/false）；`Sat x (eqZero p) := eval₂ (algebraMap ℚ ℝ) x p = 0`，闭包为 `∃ x : ν → ℝ, Sat x φ`。变量 ν 用带标签的 X/G/x 三类坐标，复用 `chartPoly_eval` 时将其中 X/G 两类的和嵌入 ν，先证重命名后评价等式。秩原子在编码前展开为子式等式或不等式；秩零的下界为真。最终目标 `DEC input ↔ early input ∨ ∃ i : ChartIndex …, ∃ x, Sat x (chartFormula input i)`；FPT 核算必须计入实际展开的子式数。
