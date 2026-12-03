# TODO_LEAN：06.02.02 前缀判据

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/06_Kronecker结构约化/06.02_组合判据与动态规划/06.02.02_前缀判据.md`。

- 当前状态：**partial**
- 已形式化：3 行；待补：3 行

## 已形式化

- 嵌套族的交等于最小标签项 ｜ `Q1.Section06_Kronecker.Subsection02_Combinatorics.R06_02_02_PrefixCriterion.PinnedPrefix` ｜ 完整
- **Hall 型前缀判据** ｜ `同上` ｜ 完整
- 列形式（一般指标集） ｜ `...PinnedPrefixColumns` ｜ 完整

## 待补的 Lean 内容

- 结论 68 的计数形式（c(e_j)≥j 与 g(e_j)=j ⇒ Σ=D_det） ｜ — ｜ 未迁
- 结论 68 的 c(e_j)/g(e_j)/D_det 计数形式 ｜ — ｜ 未形式化（registry 登记）
- PinnedDP / PinnedMaxLast（DP 与最大末项压缩）未迁 ｜ — ｜ 未形式化（registry 登记）

## registry 登记的缺口

- 结论 68 的 c(e_j)/g(e_j)/D_det 计数形式
- PinnedDP / PinnedMaxLast（DP 与最大末项压缩）未迁

## 已知困难与边界（摘自 §4.1/§4.2）

- 文档 §4 尚未给出具体边界；形式化时需补。

## 验收标准

- `lake build Q1.Section06_Kronecker.Subsection02_Combinatorics.R06_02_02_PrefixCriterion.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 从已有声明接续

用列索引而非次数值集合记录重数，并对有序次数的初段应用 hall_iff_prefix_columns。一般点及例外频率分别计算秩，再合成为 c、g 和 D_det 的阈值供 DP 调用。

## Lean 实施框架

现有入口为 `Q1.Section06_Kronecker.Subsection02_Combinatorics.R06_02_02_PrefixCriterion.Main`。 可用声明包括 `sup_eq_min`、`hall_iff_prefix`、`hall_iff_prefix_columns`。 待证目标见[数学陈述与证明](<../../../../../docs/成果/06_Kronecker结构约化/06.02_组合判据与动态规划/06.02.02_前缀判据.md>)的 §2.4 和 §3.1。

### 接口与表示

定义 `allowedAt (x : Point) (e : ℕ)` 的降序旗及 `c e`、`g e`、`D_det e`。先写固定频率的 `hall_iff_prefix_at`，再量化频率并组合各计数条件。

### 声明草图

下列是目标类型的草图。大写辅助谓词、数据类型和未绑定记号按上面的表示补齐，已有声明沿用现有签名。

```text
hall_iff_prefix_at (x : Point) (degrees : Fin j → ℕ) (h : Antitone degrees) :
  HallAt x degrees ↔ ∀ i : Fin j, i.val + 1 ≤ Module.finrank K (allowedAt x (degrees i))
```

### 证明顺序

对排序后的 `Fin j` 标签用 `hall_iff_prefix_columns`；建立嵌套性与有重标签的前缀计数。将频率拆成一般开集和有限例外点，从秩/纤维维数推出实际阈值。与 DP 的转移谓词保持同一编号和累计次数。

### 验收

对无穷远、重复次数及零长度前缀分别检查。行列式阈值的额外充分性须引用已证明的对应命题。

## 分步实现与验证

1. **先拆出可独立验证的引理**

   固定点以 `V e` 表示允许空间，实参标签用 `Fin j` 而 e 是次数。证明 `e₁ ≤ e₂ → V e₂ ≤ V e₁` 后调用 `hall_iff_prefix_columns`。按降序列表时等值标签用基数比较处理，避免对次数去重。

2. **衔接到本成果的核心证明**

   先定义 `rankAt x e`，再定义一般秩为最大可达秩、例外集为选定非零子式的零点或无穷远。分别证明必要与充分的维数条件，再把 `c`、`g`、`D_det` 接到 `Allowed` 的参数次序。

3. **收束到可验收的声明**

   缺失的行列式阈值等价需要双向证书。先证明给定合法前缀可计算每个阈值，验收一个重复次数的前缀和一个无穷远的显式例子。

4. **逐层检查**

   在 `lean/` 下先运行 `lake env lean <新增证明文件的相对路径>`，确认当前子引理单独通过；把新增模块导入成果入口后运行 `lake build Q1.Section06_Kronecker.Subsection02_Combinatorics.R06_02_02_PrefixCriterion.Main`。 对最终声明用 `#check @声明名` 检查所有假设和量词，用 `#print axioms 声明名` 检查证明依赖。
