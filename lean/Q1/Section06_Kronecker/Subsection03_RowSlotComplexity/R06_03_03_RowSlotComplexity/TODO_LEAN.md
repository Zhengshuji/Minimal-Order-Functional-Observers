# TODO_LEAN：06.03.03 位复杂度账本

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/06_Kronecker结构约化/06.03_行槽模型与复杂度/06.03.03_位复杂度账本.md`。

- 当前状态：**partial**
- 已形式化：1 行；待补：1 行

## 已形式化

- 证明起点 ｜ `bitBudget` ｜ 辅助声明已编译，主定理待证

## 待补的 Lean 内容

- 本条 ｜ — ｜ 未形式化（见审计记录）

## registry 登记的缺口

- registry 未单独登记可枚举缺口（或缺口已并入上节）。

## 已知困难与边界（摘自 §4.1/§4.2）

- 文档 §4 尚未给出具体边界；形式化时需补。

## 验收标准

- `lake build Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.R06_03_03_RowSlotComplexity.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 从已有声明接续

入口为 `Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.R06_03_03_RowSlotComplexity.Main`。

`bitBudget` 给出本条的起点。先给各子程序定义按位成本，以 n 和最大输入系数位长 H₀ 统一支配。先乘调用次数、追踪跨轮高度，再以 budget_add 合并顺序执行的成本。行满秩与行槽的提升和回溯分别核算。

用位长 bᵢ 建立跨轮递推并求解；仅有 bᵢ₊₁≤n·bᵢ 会允许指数增长。总成本应累计各轮费用。

## Lean 实施框架

现有入口为 `Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.R06_03_03_RowSlotComplexity.Main`。 可用声明包括 `bitBudget`。 待证目标见[数学陈述与证明](<../../../../../docs/成果/06_Kronecker结构约化/06.03_行槽模型与复杂度/06.03.03_位复杂度账本.md>)的 §2.4 和 §3.1。

### 接口与表示

用带输入/输出位长的代价记录描述有理原语、加边子式、搜索查询与回溯。`bitBudget` 只作为汇总目标，先证明每环节可实际验证的界。

### 声明草图

下列是目标类型的草图。大写辅助谓词、数据类型和未绑定记号按上面的表示补齐，已有声明沿用现有签名。

```text
height_each_round (i : ℕ) (hi : i ≤ numberOfRounds input) :
  coefficientBitHeight (stateAfter input i) ≤ aPrioriHeight input
bit_cost_total : bitCost (run input) ≤ bitBudget constant n inputHeight
```

### 证明顺序

对每轮记录最大分子和分母位长。证明由初始输入或不变子式统一控制，或给出可求和的增长递推。再用已证查询次数累计成本，验证 n 与输入最大系数高度的指数；对两种提升分支独立核算。

### 验收

每轮位长乘多项式因子会允许指数增长。跨轮位长或行槽专项账本未闭合时保留候选状态。

## 分步实现与验证

1. **先拆出可独立验证的引理**

   先在 Lean 定义可执行原语和代价计数，分别记录乘法、整除、gcd、Bareiss 中间整数长度。加边矩阵的维数与高度用输入数据记录，证每轮只执行已计数的有限查询。

2. **衔接到本成果的核心证明**

   跨轮先尝试将每个系数表达成原始有理数据的统一大小子式之比，由固定子式规模给独立于轮数的位长界。若采用递推，要在位长层证明 `b(i+1)≤b(i)+inc(i)` 等可累计形式并对增量求和。

3. **收束到可验收的声明**

   完成组件后用 `Finset.sum_le_sum` 汇总，显式代入轮数与每个原语的次数指数。当前纸面若仅有乘法递推，记录这一步还缺的界，别把项目中的 candidate 变成 Lean 公理。

4. **逐层检查**

   在 `lean/` 下先运行 `lake env lean <新增证明文件的相对路径>`，确认当前子引理单独通过；把新增模块导入成果入口后运行 `lake build Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.R06_03_03_RowSlotComplexity.Main`。 对最终声明用 `#check @声明名` 检查所有假设和量词，用 `#print axioms 声明名` 检查证明依赖。
