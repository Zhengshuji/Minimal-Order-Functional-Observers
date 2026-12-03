# TODO_LEAN：05.02.01 坏集的代数刻画与固定谱因子

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/05_纤维几何与固定行模型/05.02_坏集与分层几何/05.02.01_坏集的代数刻画与固定谱因子.md`。

- 当前状态：**partial**
- 已形式化：1 行；待补：3 行

## 已形式化

- 证明起点 ｜ `uniform_implies_pointwise` ｜ 辅助声明已编译，主定理待证

## 待补的 Lean 内容

- 结论 51（每点坏） ｜ — ｜ 未形式化（本条缺口）
- 结论 52（系数判据） ｜ — ｜ 未形式化（本条缺口）
- 结论 53（固定谱因子） ｜ — ｜ 未形式化（本条缺口）

## registry 登记的缺口

- registry 未单独登记可枚举缺口（或缺口已并入上节）。

## 已知困难与边界（摘自 §4.1/§4.2）

- 三条结论均未形式化。
- 结论 53 的 incidence 维数论证是本 Section 的核心长证明；合并/改写时不得压缩。
- 结论 52 的 $q_{I,m}$ 依赖子式的具体展开，换基或换坐标会改变多项式族，但公共根的存在性不变。

## 验收标准

- `lake build Q1.Section05_FibreGeometry.Subsection02_BadSets.R05_02_01_BadSetAlgebra.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 从已有声明接续

入口为 `Q1.Section05_FibreGeometry.Subsection02_BadSets.R05_02_01_BadSetAlgebra.Main`。

`uniform_implies_pointwise` 给出本条的起点。令 F 为非空相容纤维、K=ℂ，drops 表示所有最大子式消失。将子式按纤维变量展开以建立一致坏的系数判据。困难方向需使用 q>d′ 及共通方向假设，证明公共因子与纤维参数无关，再选其复根。

## Lean 实施框架

现有入口为 `Q1.Section05_FibreGeometry.Subsection02_BadSets.R05_02_01_BadSetAlgebra.Main`。 可用声明包括 `uniform_implies_pointwise`。 待证目标见[数学陈述与证明](<../../../../../docs/成果/05_纤维几何与固定行模型/05.02_坏集与分层几何/05.02.01_坏集的代数刻画与固定谱因子.md>)的 §2.4 和 §3.1。

### 接口与表示

先定义 `PointwiseBad := ∀ y, ∃ λ, Drops y λ` 与 `UniformBad := ∃ λ, ∀ y, Drops y λ`。三个结论分别对应 gcd 特化、系数根判据和关联簇投影维数。

### 声明草图

下列是目标类型的草图。大写辅助谓词、数据类型和未绑定记号按上面的表示补齐，已有声明沿用现有签名。

```text
uniform_bad_iff_coeff_root : UniformBad fibre ↔
  ∃ z : ℂ, ∀ i m, (coeffPolynomial i m).eval z = 0
pointwise_iff_uniform (hq : d < q) (hdir : CommonDirection fibre) :
  PointwiseBad fibre ↔ UniformBad fibre
```

### 证明顺序

取非零常数首项的子式以保证公共因子特化。系数判据用无限域上多项式函数的单射性。对移动核向量的关联集按 `M_dir v ≠ 0` 分支计算每行一条方程，像闭包维数严格小于参数空间；在剩余稠密开集上，公共频率落入有限集，用不可约性和有限并闭得到统一频率。

### 验收

需要 `q>d′` 及共通方向假设的只有固定谱因子步骤。不得从逐点坏直接交换量词。

## 分步实现与验证

1. **先拆出可独立验证的引理**

   对每个子式按 y 展开，先固定 λ 证明 `∀ y, f(λ,y)=0 ↔ ∀ m, coeff m=0`。前向用无限域上评价函数的注入性，反向用 `MvPolynomial.ext` 得多项式为零，避免展开所有变量组合。

2. **衔接到本成果的核心证明**

   关联簇移动部分选 `M_dir v` 的一个非零坐标 j。在该主开覆盖上对每一行 Y 解第 j 个变量，其他项自由；先把这个显式仿射等价证明出来，作为后续维数引理输入。

3. **收束到可验收的声明**

   固定部分用首项非零的 d′ 阶子式将频率限制到有限根集合。对每个频率定义参数闭子集；由有限并覆盖稠密开集推出覆盖全空间，再用不可约空间有限闭覆盖的引理取一个整空间的分支。若需 gcd 与参数无关，再另外做清分母和有限首一因子论证。

4. **逐层检查**

   在 `lean/` 下先运行 `lake env lean <新增证明文件的相对路径>`，确认当前子引理单独通过；把新增模块导入成果入口后运行 `lake build Q1.Section05_FibreGeometry.Subsection02_BadSets.R05_02_01_BadSetAlgebra.Main`。 对最终声明用 `#check @声明名` 检查所有假设和量词，用 `#print axioms 声明名` 检查证明依赖。
