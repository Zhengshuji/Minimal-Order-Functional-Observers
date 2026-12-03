# TODO_LEAN：05.01.03 单边随机见证检验

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/05_纤维几何与固定行模型/05.01_纤维结构与谱判据/05.01.03_单边随机见证检验.md`。

- 当前状态：**partial**
- 已形式化：1 行；待补：1 行

## 已形式化

- 证明起点 ｜ `accept_sound` ｜ 辅助声明已编译，主定理待证

## 待补的 Lean 内容

- 结论 49、50 ｜ — ｜ 未形式化（本条缺口）

## registry 登记的缺口

- registry 未单独登记可枚举缺口（或缺口已并入上节）。

## 已知困难与边界（摘自 §4.1/§4.2）

- 本条完全未形式化。
- 结论 49 依赖 05.01.02 的判据与结论 50；后者需要 $K$ 是无限域（有限多个真子空间不能覆盖）。
- 该检验可作为独立的内层检验使用，但不构成完整的 DEC 判定过程。

## 验收标准

- `lake build Q1.Section05_FibreGeometry.Subsection01_FibreStructure.R05_01_03_OneSidedTest.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 从已有声明接续

入口为 `Q1.Section05_FibreGeometry.Subsection01_FibreStructure.R05_01_03_OneSidedTest.Main`。

`accept_sound` 给出本条的起点。取 D 为固定尺寸的 Sylvester 行列式。利用公共根证明 vanishes，再以不掉次的首成员排除特化退化。对可行纤维分别控制坏系数和坏特化点的网格计数，假设两个网格非空且独立抽取。

## Lean 实施框架

现有入口为 `Q1.Section05_FibreGeometry.Subsection01_FibreStructure.R05_01_03_OneSidedTest.Main`。 可用声明包括 `accept_sound`。 待证目标见[数学陈述与证明](<../../../../../docs/成果/05_纤维几何与固定行模型/05.01_纤维结构与谱判据/05.01.03_单边随机见证检验.md>)的 §2.4 和 §3.1。

### 接口与表示

建立带补零次数的 `sylvesterDet` 和两个产品网格的抽样规格。目标拆成 `bad → ∀ c y, D c y = 0`、好系数的非零条件、失败点计数。

### 声明草图

下列是目标类型的草图。大写辅助谓词、数据类型和未绑定记号按上面的表示补齐，已有声明沿用现有签名。

```text
sample_count_bound (hgood : FibreGood fibre) (hS : S.Nonempty) (hC : Sc.Nonempty) :
  rejectionProbability S Sc ≤ 2*(d : ℚ)^2/S.card + (d : ℚ)/Sc.card
```

### 证明顺序

固定一个首项不掉次的子式，证明公共根使 Sylvester 行列式为零。对余项线性组合避开有限个根给出的超平面，再分别证明关于参数和系数的总次数上界，应用 Schwartz–Zippel 后做失败概率并集界。

### 验收

`S` 和 `S_c` 表示每个坐标采样的非空有限集合。系数取值使组合降次时，使用固定尺寸与首项不掉次的引理处理。

## 分步实现与验证

1. **先拆出可独立验证的引理**

   以 `Polynomial` 系数向量定义 Sylvester 矩阵，入口先做固定尺寸。公共根 α 给向量 `(1,α,…)`，是非零核见证；逐行求和化为平移的多项式在 α 处为零。先构造这条 `det=0` 单向引理即可调用 `accept_sound`。

2. **衔接到本成果的核心证明**

   好系数分支对首多项式的每个互异根取一个非零线性形式，乘起来得非零 `MvPolynomial`。有限积非零用整环，次数相加界用根数≤d′。若线性组合降次，另证补零的 Sylvester 判据仍等价于无共同根，前提是固定首多项式的首系数非零。

3. **收束到可验收的声明**

   先写确定性计数，再定义均匀概率为失败数除以网格基数。对乘积样本用两阶段拆失败集合，固定 c 之后再计 t；分母非零从两个网格非空得到。

4. **逐层检查**

   在 `lean/` 下先运行 `lake env lean <新增证明文件的相对路径>`，确认当前子引理单独通过；把新增模块导入成果入口后运行 `lake build Q1.Section05_FibreGeometry.Subsection01_FibreStructure.R05_01_03_OneSidedTest.Main`。 对最终声明用 `#check @声明名` 检查所有假设和量词，用 `#print axioms 声明名` 检查证明依赖。
