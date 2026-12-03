# TODO_LEAN：06.03.04 主定理与复杂度状态

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/06_Kronecker结构约化/06.03_行槽模型与复杂度/06.03.04_主定理与复杂度状态.md`。

- 当前状态：**partial**
- 已形式化：1 行；待补：1 行

## 已形式化

- 证明起点 ｜ `truncateSlotMinimum` ｜ 辅助声明已编译，主定理待证

## 待补的 Lean 内容

- 本条 ｜ — ｜ 未形式化（见审计记录）

## registry 登记的缺口

- registry 未单独登记可枚举缺口（或缺口已并入上节）。

## 已知困难与边界（摘自 §4.1/§4.2）

- 文档 §4 尚未给出具体边界；形式化时需补。

## 验收标准

- `lake build Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.R06_03_04_RowSlotComplexity.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 从已有声明接续

入口为 `Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.R06_03_04_RowSlotComplexity.Main`。

`truncateSlotMinimum` 给出本条的起点。用无界行槽算法的最小性与有理见证证明截回后的 OPT/FIND 正确。多项式位界需单独依赖行槽版位账本；在账本闭合前保留为候选。其他两种约定需搜索全部可达维数。

## Lean 实施框架

现有入口为 `Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.R06_03_04_RowSlotComplexity.Main`。 可用声明包括 `truncateSlotMinimum`。 待证目标见[数学陈述与证明](<../../../../../docs/成果/06_Kronecker结构约化/06.03_行槽模型与复杂度/06.03.04_主定理与复杂度状态.md>)的 §2.4 和 §3.1。

### 接口与表示

建议分别给 `solveSlot_correct`、两个独立性变体正确性、`truncateSlotMinimum` 的原始范围接口及三套复杂度推导。

### 声明草图

下列是目标类型的草图。大写辅助谓词、数据类型和未绑定记号按上面的表示补齐，已有声明沿用现有签名。

```text
solve_original_correct : CorrectDECOPTFind rowSlotModel (solveOriginal input)
solve_original_polynomial (h : SlotBitLedgerClosed solver) :
  ∃ c d : ℕ, ∀ input, bitCost (solver input) ≤ c * inputSize input ^ d
```

### 证明顺序

正确性由结构归约、列选择、DP、提升和实际见证验证串起来。截回证明以无界最小值为输入：超过 n 就没有范围内解，反之同一见证保留；独立性变体遍历全部可达维数。有理见证要保留有理数据与实/复谱验证的转换。

### 验收

把位账本作为复杂度证明的显式前置。未闭合的行槽总位界不作为 Lean 已证结论。

## 分步实现与验证

1. **先拆出可独立验证的引理**

   先定义返回值规格，DEC 接受当且仅当存在设计，OPT `some q` 要求最小性，FIND 还要求矩阵满足两条原始秩条件。可先验证单个见证的提升和复谱，再组合搜索正确性。

2. **衔接到本成果的核心证明**

   `truncateSlotMinimum` 的 `some` 分支直接用原始范围守卫与无界最小性；`none` 分清无界无解与最小值越界。带独立性模型要调用自己的可达维数判据，有理输出复用精确提升。

3. **收束到可验收的声明**

   最后才声明位复杂度定理，把输入编码、算法实现和适用模型下的跨轮账本作为可核验前提。除非证明账本，保持正确性与复杂度两个声明独立。

4. **逐层检查**

   在 `lean/` 下先运行 `lake env lean <新增证明文件的相对路径>`，确认当前子引理单独通过；把新增模块导入成果入口后运行 `lake build Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.R06_03_04_RowSlotComplexity.Main`。 对最终声明用 `#check @声明名` 检查所有假设和量词，用 `#print axioms 声明名` 检查证明依赖。

## 已验证的增量

若无界行槽求解器给出最小可行阶或无解证书，截到 q≤n 后仍给出范围内最小值或范围内无解证书。
