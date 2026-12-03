# TODO_LEAN：03.02.01 固定阶判定与多项式时间上界

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/03_参数化与复杂度/03.02_固定阶多项式判定/03.02.01_固定阶判定与多项式时间上界.md`。

- 当前状态：**partial**
- 已形式化：3 行；待补：3 行

## 已形式化

- 图卡个数上界 ｜ `Q1.Section03_ParametricComplexity.Subsection02_FixedOrder.R03_02_01_FixedOrder.ChartCount` ｜ 完整
- 指数复合 ｜ `同上` ｜ 完整
- β ≤ 240 q n^5 L 的多项式上界 ｜ `同上` ｜ 完整

## 待补的 Lean 内容

- 图卡计数到算法复杂度（定理 1 的界） ｜ — ｜ 未迁
- pivot chart 数据 ｜ — ｜ 未迁（旧 `PivotChartData`，依赖 `PivotFactorization`）
- 02.04.01 的有理 chart 数据实例化 ｜ — ｜ 未形式化（registry 登记）

## registry 登记的缺口

- 02.04.01 的有理 chart 数据实例化
- pivot chart 数据（PivotChartData）

## 已知困难与边界（摘自 §4.1/§4.2）

- **未形式化项**：Theorem 1 的整体复杂度界与 pivot chart 数据未迁到 Lean；3.2 只覆盖图卡计数、指数复合与 $\beta$ 的位长界。
- **上界而非实现**：$\mathcal L^{O(q^2)}$ 是位操作上界，本条不给出可运行实现或实测常数；$\beta\le240q\,n^5\mathcal L$ 中的常数未优化。
- **条件性**：位界依赖 Renegar 型实代数判定后端，后端本身的实现与常数不在本条范围内。
- **不是 FPT**：指数依赖 $q$，不能读成关于 $q$ 的 FPT；与 03.03.01 的 $\ell$-FPT 界不可互相推出。

## 验收标准

- `lake build Q1.Section03_ParametricComplexity.Subsection02_FixedOrder.R03_02_01_FixedOrder.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 从已有声明接续

为选定枢轴的坐标矩阵编码自由列和单位列；从非零子式构造图卡见证，反向读出可行子空间。把 chart_count_le_pow 与每支实代数判定代价相乘，然后替换 β 为输入长度上界。

- 定理 1 的整体复杂度界（依赖 03.01.01 的 β 与 02.04.01 的 chart 数据）

## Lean 实施框架

现有入口为 `Q1.Section03_ParametricComplexity.Subsection02_FixedOrder.R03_02_01_FixedOrder.Main`。 可用声明包括 `chart_count_le`、`chart_count_le_pow`、`beta_le_L_pow`。 待证目标见[数学陈述与证明](<../../../../../docs/成果/03_参数化与复杂度/03.02_固定阶多项式判定/03.02.01_固定阶判定与多项式时间上界.md>)的 §2.4 和 §3.1。

### 接口与表示

用 `PivotChartData` 保存所选列、单位子阵证书和原始固定行/行对数据。目标接口分为 `chart_iff_witness` 和 `fixedOrder_bitBound`。

### 声明草图

下列是目标类型的草图。大写辅助谓词、数据类型和未绑定记号按上面的表示补齐，已有声明沿用现有签名。

```text
fixed_order_chart_iff : DECOriginal input q ↔
  ZeroRankBranch input q ∨ ∃ chart : PivotChartData input q, ChartSat chart
fixed_order_budget (solver : RealDecisionBackend) :
  BitCost (decideByCharts solver input q) ≤ chartCount input q * perChartBudget input q
```

### 证明顺序

从可行设计选秩分解的枢轴，构造图卡未知量；反向用秩一致判据解 `B`，以行对原像组装 `R`，以 Gram 证书恢复复谱。`ω=0` 独立检查。再把 `chart_count_le_pow` 的枚举数乘后端每支成本，代入 `β` 界并明确后端输入输出契约。

### 验收

验收时 `q` 固定但输入维数可变。检查图卡有理常量与实未知量类型不同，端到端时间另需可执行位模型。

## 分步实现与验证

1. **先拆出可独立验证的引理**

   枢轴索引用嵌入 `Fin ω ↪ Fin k` 保存顺序。先证明 `X` 是 H 的枢轴列，及 `B.submatrix id J = 1`；若矩阵左逆难直接构造，用已有 rank factorization 的列满秩结果先得线性映射单射再选左逆。

2. **衔接到本成果的核心证明**

   反向逐条解码图卡的解：秩一致判据解 B，`X_iB/G_iB` 给规定行，零化子条件给实际自由行的 `mem_rowSpace_iff_exists_vecMul`。通过 `Matrix.fromRows_mul` 把逐行等式组合，最后改写铅笔 `(λX−G)B`，用 B 的右逆证明秩的反向不等式。

3. **收束到可验收的声明**

   单支代价先在统一后端中编码变量和约束，再用 `chart_count_le`，分别界枚举开销、调用总数与输出处理。验收一支 `ω=0`、一支 `ω>0` 的正确性。

4. **逐层检查**

   在 `lean/` 下先运行 `lake env lean <新增证明文件的相对路径>`，确认当前子引理单独通过；把新增模块导入成果入口后运行 `lake build Q1.Section03_ParametricComplexity.Subsection02_FixedOrder.R03_02_01_FixedOrder.Main`。 对最终声明用 `#check @声明名` 检查所有假设和量词，用 `#print axioms 声明名` 检查证明依赖。
