# TODO_LEAN：05.02.02 分层闭性与不可行刻画

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/05_纤维几何与固定行模型/05.02_坏集与分层几何/05.02.02_分层闭性与不可行刻画.md`。

- 当前状态：**partial**
- 已形式化：1 行；待补：5 行

## 已形式化

- 证明起点 ｜ `no_feasible_iff_subset` ｜ 辅助声明已编译，主定理待证

## 待补的 Lean 内容

- 结论 54（层上闭性） ｜ — ｜ 未形式化（本条缺口）
- 结论 55（闭性定理） ｜ — ｜ 未形式化（本条缺口）
- 结论 56（不可行刻画） ｜ — ｜ 未形式化（本条缺口）
- 结论 57（列消失） ｜ — ｜ 未形式化（本条缺口）
- 结论 58（列相关） ｜ — ｜ 未形式化（本条缺口）

## registry 登记的缺口

- registry 未单独登记可枚举缺口（或缺口已并入上节）。

## 已知困难与边界（摘自 §4.1/§4.2）

- 五条结论均未形式化。
- 结论 54 的三步证明（多项式框架、齐次化与投影、拼装）是层上闭性的完整论证，不得压缩。
- 结论 57、58 是充分条件，不是必要条件；它们分别对应列消失与列相关两种掉秩机制。
- 结论 56 的稠密性只在不可约分支内成立，不能跨分支。

## 验收标准

- `lake build Q1.Section05_FibreGeometry.Subsection02_BadSets.R05_02_02_StratifiedClosure.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 从已有声明接续

入口为 `Q1.Section05_FibreGeometry.Subsection02_BadSets.R05_02_02_StratifiedClosure.Main`。

`no_feasible_iff_subset` 给出本条的起点。以常交维数层的子类型为 X。用系数判据描述坏集，在局部图卡上证明其闭性并粘合；再在相容层取补，最后在每个相交的不可约分支上应用非空开集稠密性。

## Lean 实施框架

现有入口为 `Q1.Section05_FibreGeometry.Subsection02_BadSets.R05_02_02_StratifiedClosure.Main`。 可用声明包括 `no_feasible_iff_subset`。 待证目标见[数学陈述与证明](<../../../../../docs/成果/05_纤维几何与固定行模型/05.02_坏集与分层几何/05.02.02_分层闭性与不可行刻画.md>)的 §2.4 和 §3.1。

### 接口与表示

以常交维数的 Grassmann 图卡子类型为载体。为相容集的闭性、坏集的闭性、相对补和列秩反证分别定义接口。

### 声明草图

下列是目标类型的草图。大写辅助谓词、数据类型和未绑定记号按上面的表示补齐，已有声明沿用现有签名。

```text
uniform_bad_closed (a : ℕ) : IsClosed (uniformBadSet : Set (IntersectionStratum a))
no_feasible_on_stratum : (¬ ∃ U ∈ compatible, U ∉ bad) ↔ compatible ⊆ bad
```

### 证明顺序

在固定秩枢轴的主开集上以 Cramer 法则选择方向基和仿射特解，分母在该块可逆。将系数条件齐次化为 `P¹` 上的闭关联集，排除无穷远点并用射影投影闭性。按相对开覆盖粘合，再取相容层内的补。结论 57–58 先独立实现列数及核维数秩界。

### 验收

每层单独闭合。密度只在与可行开集相交的不可约分支上陈述。核维数充分条件可先在矩阵层验证。

## 分步实现与验证

1. **先拆出可独立验证的引理**

   图卡上把常交维数转成堆叠矩阵恒秩。用固定的非零枢轴子式定义相对主开集，在该开集的局部化环中构造 Cramer 特解；矩阵秩不增加写为全部高一阶子式消失。

2. **衔接到本成果的核心证明**

   以齐次坐标表示频率：先用非零对 `(s,t)` 并证明条件对非零标量不变，再下降到射影点。首项子式保证 t=0 无解。将射影投影闭性单独写成命题，再由覆盖上的补集开证明整个常维层的坏集闭性。

3. **收束到可验收的声明**

   先落地可独立验证的 57–58：零列版把线性映射限制到其余列的坐标子空间，核版对 `LinearMap.finrank_range_add_finrank_ker` 代入给定子空间包含。密度只在某个命中开集的不可约分支上应用。

4. **逐层检查**

   在 `lean/` 下先运行 `lake env lean <新增证明文件的相对路径>`，确认当前子引理单独通过；把新增模块导入成果入口后运行 `lake build Q1.Section05_FibreGeometry.Subsection02_BadSets.R05_02_02_StratifiedClosure.Main`。 对最终声明用 `#check @声明名` 检查所有假设和量词，用 `#print axioms 声明名` 检查证明依赖。
