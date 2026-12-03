# TODO_LEAN：06.01.02 子丛表示与维数公式

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/06_Kronecker结构约化/06.01_几何约化/06.01.02_子丛表示与维数公式.md`。

- 当前状态：**partial**
- 已形式化：1 行；待补：1 行

## 已形式化

- 证明起点 ｜ `sectionDimension` ｜ 辅助声明已编译，主定理待证

## 待补的 Lean 内容

- 本条 ｜ — ｜ 未形式化（见审计记录）

## registry 登记的缺口

- registry 未单独登记可枚举缺口（或缺口已并入上节）。

## 已知困难与边界（摘自 §4.1/§4.2）

- 文档 §4 尚未给出具体边界；形式化时需补。

## 验收标准

- `lake build Q1.Section06_Kronecker.Subsection01_GeometricReduction.R06_01_02_GeometricReduction.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 从已有声明接续

入口为 `Q1.Section06_Kronecker.Subsection01_GeometricReduction.R06_01_02_GeometricReduction.Main`。

`sectionDimension` 给出本条的起点。用非负分裂次数列表表示核丛，每个 O(e) 的全局截面维数为 e+1；利用直和对列表归纳。几何步骤需在 P¹ 上验证两次截面满射及核丛分裂，最后以正合列维数相减。

## Lean 实施框架

现有入口为 `Q1.Section06_Kronecker.Subsection01_GeometricReduction.R06_01_02_GeometricReduction.Main`。 可用声明包括 `sectionDimension`。 待证目标见[数学陈述与证明](<../../../../../docs/成果/06_Kronecker结构约化/06.01_几何约化/06.01.02_子丛表示与维数公式.md>)的 §2.4 和 §3.1。

### 接口与表示

先用二元齐次多项式的定次部分表示 `H⁰(O(a))`，单块构造截面对偶与右铅笔的显式坐标，并用 `sectionDimension` 汇总。几何文件再定义 `KernelBundleWitness` 所需的嵌入、商丛及两次截面正合条件。

### 声明草图

下列是目标类型的草图。大写辅助谓词、数据类型和未绑定记号按上面的表示补齐，已有声明沿用现有签名。

```text
kernel_dimension (witness : KernelBundleWitness W) :
  Module.finrank ℂ W + sectionDimension witness.splittingDegrees = sectionDimension a
kernel_witness_iff : FeasibleSpace W ↔ Nonempty (KernelBundleWitness W)
```

### 证明顺序

已有核丛见证时，利用扭转 -1 的长正合列和 `H¹` 消失证明分裂次数非负，利用零化子等式导出维数。H1 仍需从可行 W 构造该见证，H3 仍需给出逐频评价与受限铅笔的交换图，并从图中推出满射。

### 验收

先检查单右块的源、目标维数和无穷远频率，再推到直和。H1/H3 要留在候选接口，不能用两张截面满射证书直接代替。

## 分步实现与验证

1. **先拆出可独立验证的引理**

   用定次二元齐次单项式的 `Fin (a+1)` 坐标实现模型，乘两个坐标变量分别给移位映射。逐索引核验它们的对偶矩阵就是右块的两个投影。用 `LinearEquiv` 组合直和，证明截面维数公式。

2. **衔接到本成果的核心证明**

   把几何依赖变成能逐个实例化的记录：嵌入、商丛、两组截面映射、核的截面识别、评价交换图。对已有见证，用正合性及 `finrank_range_add_finrank_ker` 先完成维数公式，无需等待几何构造。

3. **收束到可验收的声明**

   H1 要从 W 的零化子实际构造核丛，并验证扭转前后的两个截面条件。H3 要构造频点评价与 `πλ|W` 的交换图，单块验算包含无穷远；尚无证明时只导出接受交换图的条件性引理。

4. **逐层检查**

   在 `lean/` 下先运行 `lake env lean <新增证明文件的相对路径>`，确认当前子引理单独通过；把新增模块导入成果入口后运行 `lake build Q1.Section06_Kronecker.Subsection01_GeometricReduction.R06_01_02_GeometricReduction.Main`。 对最终声明用 `#check @声明名` 检查所有假设和量词，用 `#print axioms 声明名` 检查证明依赖。
