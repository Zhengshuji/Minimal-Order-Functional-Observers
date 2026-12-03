# TODO_LEAN：06.01.01 原始压缩与右块提取

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/06_Kronecker结构约化/06.01_几何约化/06.01.01_原始压缩与右块提取.md`。

- 当前状态：**partial**
- 已形式化：1 行；待补：1 行

## 已形式化

- 证明起点 ｜ `kernel_le_of_preimage` ｜ 辅助声明已编译，主定理待证

## 待补的 Lean 内容

- 本条 ｜ — ｜ 未形式化（见审计记录）

## registry 登记的缺口

- registry 未单独登记可枚举缺口（或缺口已并入上节）。

## 已知困难与边界（摘自 §4.1/§4.2）

- 文档 §4 尚未给出具体边界；形式化时需补。

## 验收标准

- `lake build Q1.Section06_Kronecker.Subsection01_GeometricReduction.R06_01_01_GeometricReduction.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 从已有声明接续

入口为 `Q1.Section06_Kronecker.Subsection01_GeometricReduction.R06_01_01_GeometricReduction.Main`。

`kernel_le_of_preimage` 给出本条的起点。用共享行对映射实例化 ρ。先建立可观测行空间 O 的像等于右块和，再证明完整原像等式，才可调用本引理。对块逐一计算秩增量差，分别排除正则块和左块贡献。

## Lean 实施框架

现有入口为 `Q1.Section06_Kronecker.Subsection01_GeometricReduction.R06_01_01_GeometricReduction.Main`。 可用声明包括 `kernel_le_of_preimage`。 待证目标见[数学陈述与证明](<../../../../../docs/成果/06_Kronecker结构约化/06.01_几何约化/06.01.01_原始压缩与右块提取.md>)的 §2.4 和 §3.1。

### 接口与表示

定义 `observableRows C A` 为 `C*A^i` 各行的张成，`rho` 复用行对映射。先做 `ker_rho_le_observable`、`feasible_map_observable`、`feasible_le_observable_image`、`comap_map_observable` 四条不依赖标准形的引理。

### 声明草图

下列是目标类型的草图。大写辅助谓词、数据类型和未绑定记号按上面的表示补齐，已有声明沿用现有签名。

```text
feasible_le_observable_image (hW : FeasibleSpace W) : W ≤ (observableRows C A).map ρ
observable_preimage : ((observableRows C A).map ρ).comap ρ = observableRows C A
```

### 证明顺序

按纸面 A–C 做有限维部分，再为齐次铅笔严格等价建立保持像维数和多项式核的接口。G3 先证明输出注入保持压缩铅笔，在可观测链基上逐长计算对应右块，单列长度 1、2 的边界。G4/G6 以截断多项式核及其系数张成定义内在右块源，证明对换基不变，并验证有理商基可恢复指定坐标。

### 验收

标准形接口需要给出严格等价数据，不能作为空壳定理。链长与指标公式、系数空间的识别以及坐标构造以当前纸面缺口为准。

## 分步实现与验证

1. **先拆出可独立验证的引理**

   把可观测空间定义为有限行族的 `Submodule.span`。先证明 `g(ker f)` 与行对映射的核的精确成员条件，通过 `LinearMap.mem_ker` 与 `pairMap` 分量拆开。压缩数据中的输出注入不变性先用 `mul_assoc` 及 `CN=0` 做矩阵等式。

2. **衔接到本成果的核心证明**

   严格等价数据保存源与目标的线性等价及对两投影逐项交换，统一用这两条交换式转移每个齐次频率的像。右块先做单链：枚举链坐标，直接写标准移位矩阵，再 `fin_cases` 或按链长归纳识别；长度 1、2 各单证。

3. **收束到可验收的声明**

   对多项式截断核写具体系数递推，系数为 (λP−Q)f 的卷积。将核元系数张成的内在空间定义好再证明等价不变。纸面 G1/G3/G4/G6 未闭合的部分保留待证明接口，先验证已有 A–C 的有限维推导。

4. **逐层检查**

   在 `lean/` 下先运行 `lake env lean <新增证明文件的相对路径>`，确认当前子引理单独通过；把新增模块导入成果入口后运行 `lake build Q1.Section06_Kronecker.Subsection01_GeometricReduction.R06_01_01_GeometricReduction.Main`。 对最终声明用 `#check @声明名` 检查所有假设和量词，用 `#print axioms 声明名` 检查证明依赖。

## 已验证的增量

在 C N = 0 下，已证明 (A+JC)N=AN，故同一个 N 也满足两层观测方程。下一步须把输出注入及状态坐标变换接到可观测链基，证明链长与右块指标的对应。
