# TODO_LEAN：06.03.02 三种阶数约定

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/06_Kronecker结构约化/06.03_行槽模型与复杂度/06.03.02_三种阶数约定.md`。

- 当前状态：**partial**
- 已形式化：1 行；待补：1 行

## 已形式化

- 证明起点 ｜ `OrderConvention` ｜ 辅助声明已编译，主定理待证
- 行槽接受条件与单调性 ｜ `acceptsDimension_slot_iff`、`acceptsDimension_slot_succ`、`acceptsDimension_independentRows_imp_slot` ｜ 已形式化（部分）
- 固定行秩不足 ｜ `rank_fromRows_le`、`rank_fromRows_lt_of_rank_lt` ｜ 已形式化（矩阵层）

## 待补的 Lean 内容

- 本条 ｜ — ｜ 未形式化（见审计记录）

## registry 登记的缺口

- registry 未单独登记可枚举缺口（或缺口已并入上节）。

## 已知困难与边界（摘自 §4.1/§4.2）

- 文档 §4 尚未给出具体边界；形式化时需补。

## 验收标准

- `lake build Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.R06_03_02_RowSlotComplexity.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 从已有声明接续

入口为 `Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.R06_03_02_RowSlotComplexity.Main`。

`OrderConvention` 给出本条的起点。对所有可达维数 w 取存在量词。固定行独立性分别实例化为 rank L₀=r₀ 与 rank [C;L₀]=p+r₀；提升商基给下端，核内补独立行给上端。另行与原始 q≤n 范围相交。

## Lean 实施框架

现有入口为 `Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.R06_03_02_RowSlotComplexity.Main`。 可用声明包括 `OrderConvention`。 待证目标见[数学陈述与证明](<../../../../../docs/成果/06_Kronecker结构约化/06.03_行槽模型与复杂度/06.03.02_三种阶数约定.md>)的 §2.4 和 §3.1。

### 接口与表示

复用 `OrderConvention` 和 `acceptsDimension`，补声明 `dec_iff_exists_reachable_dimension`，每种模型实例化自己的固定行独立性。

### 声明草图

下列是目标类型的草图。大写辅助谓词、数据类型和未绑定记号按上面的表示补齐，已有声明沿用现有签名。

```text
dec_iff_exists_reachable_dimension : DECModel model input q ↔
  ∃ w ∈ reachableDimensions input, acceptsDimension model fixedRowsOK fixedOutputsOK r₀ s₀ w κ p q
```

### 证明顺序

先提升 `W/W₀` 的基，证明与规定行合并后独立，再在 `ρ⁻¹W` 中延拓。输出独立在模 `row C` 的商中做同一论证，先证 `row C≤ker ρ`。行槽模型用补零，按所有可达维数取相应区间。

### 验收

固定行相关时拒绝行满秩模型；固定块模输出行相关时拒绝输出独立模型。所有模式检查 q≥r₀，并在原始模型要求下截到 q≤n。

## 分步实现与验证

1. **先拆出可独立验证的引理**

   行满秩以 `LinearIndependent` 表示堆叠行族。对任何线性关系应用 `ρ` 后再投影到 `W/W₀`，用新行系数为零，再由固定行独立。延拓通过有限基补全，在 `ρ⁻¹W` 中选指定数量的补向量。

2. **衔接到本成果的核心证明**

   输出独立把初始独立族换成 `[C;L₀]`，投影时用 `row C ≤ ker ρ`。上端用 `q+p ≤ w+κ` 的加法形式，避免 `Nat` 减法截断造成假接受。

3. **收束到可验收的声明**

   回用现有行槽单调性，同时将固定行依赖的否决写成直接从任一完整独立族取子族矛盾。对独立性变体只判所有可达维数的区间并集。

4. **逐层检查**

   在 `lean/` 下先运行 `lake env lean <新增证明文件的相对路径>`，确认当前子引理单独通过；把新增模块导入成果入口后运行 `lake build Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.R06_03_02_RowSlotComplexity.Main`。 对最终声明用 `#check @声明名` 检查所有假设和量词，用 `#print axioms 声明名` 检查证明依赖。
