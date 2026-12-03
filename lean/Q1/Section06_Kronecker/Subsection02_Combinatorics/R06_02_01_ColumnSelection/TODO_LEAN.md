# TODO_LEAN：06.02.01 固定分裂型的选列判据

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/06_Kronecker结构约化/06.02_组合判据与动态规划/06.02.01_固定分裂型的选列判据.md`。

- 当前状态：**partial**
- 已形式化：3 行；待补：3 行

## 已形式化

- 紧集对并封闭 ｜ `Q1.Section06_Kronecker.Subsection02_Combinatorics.R06_02_01_ColumnSelection.PinnedTightSets` ｜ 完整
- 紧集对交封闭 ｜ `同上` ｜ 完整
- 一个紧集给出 Hall 饱和 ｜ `同上` ｜ 完整

## 待补的 Lean 内容

- 结论 66 的完整选列判据（逐点 Hall + 最大紧集） ｜ — ｜ 未迁（需 `PinnedRado` 的 Rado/Hall 定理）
- 06.01.02 子丛表示与维数公式（未迁） ｜ — ｜ 未形式化（registry 登记）
- Rado 型完整选列判据（PinnedRado 未迁） ｜ — ｜ 未形式化（registry 登记）

## registry 登记的缺口

- 06.01.02 子丛表示与维数公式（未迁）
- Rado 型完整选列判据（PinnedRado 未迁）

## 已知困难与边界（摘自 §4.1/§4.2）

- 文档 §4 尚未给出具体边界；形式化时需补。

## 验收标准

- `lake build Q1.Section06_Kronecker.Subsection02_Combinatorics.R06_02_01_ColumnSelection.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 从已有声明接续

对选列数归纳，在非空真紧集存在时用 tight_union 和 hall_sup_of_tight 作限制与商空间归约；无真紧集时选择一列并验证余下 Hall 不等式。还需把逐点选列与全局多项式列区分开。

## Lean 实施框架

现有入口为 `Q1.Section06_Kronecker.Subsection02_Combinatorics.R06_02_01_ColumnSelection.Main`。 可用声明包括 `tight_union`、`tight_inter`、`hall_sup_of_tight`。 待证目标见[数学陈述与证明](<../../../../../docs/成果/06_Kronecker结构约化/06.02_组合判据与动态规划/06.02.01_固定分裂型的选列判据.md>)的 §2.4 和 §3.1。

### 接口与表示

用列标签 `Fin j` 而非次数集合索引候选空间。设计 `exists_independent_choices_iff_hall` 输出逐标签取向量及 `LinearIndependent`，另写从逐点列选择到全局齐次列的桥。

### 声明草图

下列是目标类型的草图。大写辅助谓词、数据类型和未绑定记号按上面的表示补齐，已有声明沿用现有签名。

```text
exists_independent_choices_iff_hall (V : Fin j → Submodule K E) :
  (∃ x : Fin j → E, (∀ i, x i ∈ V i) ∧ LinearIndependent K x) ↔
  ∀ s : Finset (Fin j), s.card ≤ Module.finrank K (s.sup V)
```

### 证明顺序

在 Rado 证明中按标签数归纳。存在真紧集时调用 `tight_union`、`hall_sup_of_tight`，分别在紧集张成与商空间中取列后提升。不存在真紧集时选非零首列并验证商空间上的剩余 Hall 界。全局步骤要记录齐次列空间及各频点评价，检查从不同点的选择拼装统一列所需假设。

### 验收

重复次数及空标签集合必须保留。逐频点独立不自动提供同一组处处独立的列。

## 分步实现与验证

1. **先拆出可独立验证的引理**

   Hall 条件以 `Finset (Fin j)` 写，维数用 `s.sup V`，空集自动。选中真紧集时通过子集的子类型重编号，写两条 `Finset.card_image` 型等式，避免把标签等值误合并。

2. **衔接到本成果的核心证明**

   将其余空间映到紧集空间的商，借 `Submodule.mkQ` 和 `finrank` 的像核等式推导剩余 Hall。将独立选取从商提升，任意线性关系先投影消去商向量，再用紧集内的独立性。无真紧集用严格余量补偿一维商。

3. **收束到可验收的声明**

   先验证固定频率的 Rado，再为全局齐次列写出评价映射和禁止集。若没有全局选取论证，后续仅使用逐频结论。

4. **逐层检查**

   在 `lean/` 下先运行 `lake env lean <新增证明文件的相对路径>`，确认当前子引理单独通过；把新增模块导入成果入口后运行 `lake build Q1.Section06_Kronecker.Subsection02_Combinatorics.R06_02_01_ColumnSelection.Main`。 对最终声明用 `#check @声明名` 检查所有假设和量词，用 `#print axioms 声明名` 检查证明依赖。
