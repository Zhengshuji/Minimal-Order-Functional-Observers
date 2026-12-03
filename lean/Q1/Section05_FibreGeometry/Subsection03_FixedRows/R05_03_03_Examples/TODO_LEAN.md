# TODO_LEAN：05.03.03 反例与边界实例（例 23–27）

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/05_纤维几何与固定行模型/05.03_规定行模型与反例/05.03.03_反例与边界实例.md`。

- 当前状态：**partial**
- 已形式化：1 行；待补：1 行

## 已形式化

- 证明起点 ｜ `example25_no_common_root` ｜ 辅助声明已编译，主定理待证

## 待补的 Lean 内容

- 例 23–27 ｜ — ｜ 未形式化（本条缺口）

## registry 登记的缺口

- registry 未单独登记可枚举缺口（或缺口已并入上节）。

## 已知困难与边界（摘自 §4.1/§4.2）

- 五例均未形式化；例 23–27 的精确计算目前只有纸面记录，原引用的 `verification/` 脚本不在本仓库。
- 例 24 依赖 $D(s)$ 的存在性；若要给出算法，需要显式计算结式。
- 这些例子是反例/边界实例，不构成一般定理；不得把它们当作 05.02.01/05.02.02 的替代证明。

## 验收标准

- `lake build Q1.Section05_FibreGeometry.Subsection03_FixedRows.R05_03_03_Examples.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 从已有声明接续

入口为 `Q1.Section05_FibreGeometry.Subsection03_FixedRows.R05_03_03_Examples.Main`。

`example25_no_common_root` 给出本条的起点。例 25 取文中的两个 1 阶子式并应用本引理，再验证相容性。例 23、24、26、27 分别建立显式矩阵，每次从最大子式给出 Bézout 证书或公共根；涉及闭性的例子还需证明参数族退化到所述极限点。

## Lean 实施框架

现有入口为 `Q1.Section05_FibreGeometry.Subsection03_FixedRows.R05_03_03_Examples.Main`。 可用声明包括 `example25_no_common_root`。 待证目标见[数学陈述与证明](<../../../../../docs/成果/05_纤维几何与固定行模型/05.03_规定行模型与反例/05.03.03_反例与边界实例.md>)的 §2.4 和 §3.1。

### 接口与表示

为例 23–27 各建一个带具体有理矩阵和频率多项式的声明。复用 `example25_no_common_root` 和已有最大子式谱判据。

### 声明草图

下列是目标类型的草图。大写辅助谓词、数据类型和未绑定记号按上面的表示补齐，已有声明沿用现有签名。

```text
example27_bad_family (ε : ℂ) (hε : ε ≠ 0) : BadSpace (example27Space ε)
example27_good_limit : GoodSpace (example27Space 0)
example27_tendsto : Tendsto example27Space (𝓝[≠] 0) (𝓝 (example27Space 0))
```

### 证明顺序

例 23、26、27 为具体见证选两个或一组子式，给 Bézout 等式并用 `norm_num`、`ring` 检查；例 24 对坏点给固定公共根，对可行邻点给参数证书并证明非零参数任意逼近。例 27 先证每个非零参数处固定频率掉秩，再在 Grassmann 图卡证明极限。

### 验收

区分数值见证验证与拓扑结论。例 24 若用函数域 gcd，需要清分母后给出特化有效域。

## 分步实现与验证

1. **先拆出可独立验证的引理**

   矩阵定义用 `!![...]` 或 `Matrix.of`，具体下标用 `fin_cases`。求最大子式先为所用索引写 `simp` 引理，展开 1×1、2×2 行列式后 `norm_num`、`ring`。有限频率否定通过 Bézout 证书代入，避免调用未经验证的 CAS 结论。

2. **衔接到本成果的核心证明**

   对 23、26、27 只需验证用于证书的那几个子式，无须枚举全部子式；坏点需要给一个固定复根并证明所有相关子式为零。用固定核向量替代枚举子式通常更简单。

3. **收束到可验收的声明**

   24 与 27 的极限放单独引理。先构造显式图卡路径，再用连续矩阵条目与图卡映射的连续性将 `Tendsto` 送到 Grassmannian。例 24 的非零参数证书在分母非零域内证明。

4. **逐层检查**

   在 `lean/` 下先运行 `lake env lean <新增证明文件的相对路径>`，确认当前子引理单独通过；把新增模块导入成果入口后运行 `lake build Q1.Section05_FibreGeometry.Subsection03_FixedRows.R05_03_03_Examples.Main`。 对最终声明用 `#check @声明名` 检查所有假设和量词，用 `#print axioms 声明名` 检查证明依赖。
