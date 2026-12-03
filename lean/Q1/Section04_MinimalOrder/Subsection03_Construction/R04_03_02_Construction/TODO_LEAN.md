# TODO_LEAN：04.03.02 最小阶观测器的构造

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/04_最小阶与构造/04.03_判定接口与构造/04.03.02_最小阶观测器的构造.md`。

- 当前状态：**partial**
- 已形式化：1 行；待补：1 行

## 已形式化

- 证明起点 ｜ `liftRows` ｜ 辅助声明已编译，主定理待证

## 待补的 Lean 内容

- 本条 ｜ — ｜ 未形式化（见审计记录）

## registry 登记的缺口

- registry 未单独登记可枚举缺口（或缺口已并入上节）。

## 已知困难与边界（摘自 §4.1/§4.2）

- **未形式化**：3.2 无 Lean 声明。
- **条件性**：结论 41 明确以 Basu–Pollack–Roy 型精确半代数采样接口为条件；本条不实现该接口。
- **输出表示不是数值近似**：$R$ 以实一元表示加 Thom 编码给出，长度界是位长界，不是浮点精度。
- **常数非最优**：$K=t(m'-t)+2\omega\le\ell^2+2\ell$、$s,d=O(\ell+1)$ 与 $\exp\bigl(O(\ell^2\log(\ell+2))\bigr)$ 只用于申报复杂度，未优化。
- **依赖 04.03.01**：阶搜索由 $\mathrm{OPT}$ 完成，故结论 42 继承其窗口条件（G5 只可能经该窗口进入）；本条不重证 $\mathrm{OPT}$。
- **不声称有理输出**：只给精确实代数形式；$R$ 的元素不保证在 $\mathbb Q$ 上。

## 验收标准

- `lake build Q1.Section04_MinimalOrder.Subsection03_Construction.R04_03_02_Construction.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 从已有声明接续

入口为 `Q1.Section04_MinimalOrder.Subsection03_Construction.R04_03_02_Construction.Main`。

`liftRows` 给出本条的起点。令 I=Fin t、ρ 为乘 [N AN] 的行映射，用图卡行属于行空间构造 hz。此处给出存在性提升；精确算法需选定有理枢轴并解 t 个系统，追踪共享实代数参数的分母、次数与输出位长。

## Lean 实施框架

现有入口为 `Q1.Section04_MinimalOrder.Subsection03_Construction.R04_03_02_Construction.Main`。 可用声明包括 `liftRows`。 待证目标见[数学陈述与证明](<../../../../../docs/成果/04_最小阶与构造/04.03_判定接口与构造/04.03.02_最小阶观测器的构造.md>)的 §2.4 和 §3.1。

### 接口与表示

拆为精确实代数采样接口、共享一元表示、行提升正确性和位长四块。现有 `liftRows` 可作为存在性规格，算法使用有理枢轴线性解。

### 声明草图

下列是目标类型的草图。大写辅助谓词、数据类型和未绑定记号按上面的表示补齐，已有声明沿用现有签名。

```text
sample_and_lift_spec (h : ChartSat chart) :
  ∃ rep : SharedRealRepresentation, ∃ R : Matrix (Fin t) (Fin n) ℝ,
    RepresentsMatrix rep R ∧ R * M = chartRows chart ∧ outputSize rep ≤ outputBound chart
```

### 证明顺序

先由 `find-chart` 得精确参数和非零分母证书，在共同代数参数上计算 `Z`。为 `[N AN]` 选固定非零枢轴，构造其行空间上的提升并逐行验证 `R M=Z`。组合采样成本与有理线性运算造成的分母和输出编码增长。

### 验收

`t=0` 返回空行矩阵。结论 41 与 42 分别验收单图卡与端到端最小阶搜索，后端采样代价保留显式契约。

## 分步实现与验证

1. **先拆出可独立验证的引理**

   定义见证正确性检查包含代数参数的指定实根、所有分母非零、等式不等式保持。Lean 验证器先只依赖后端的这些输出字段，将几何上的可满足性与证书表示分开。

2. **衔接到本成果的核心证明**

   对提升固定一套有理枢轴，将取枢轴坐标后乘逆子阵定义为线性映射。先在 `ℚ` 证明 `lift z * M = z` 对每个行空间元素成立，再通过代数映射将等式搬到实代数数。按行 `Matrix.ext i j` 拼成全矩阵等式。

3. **收束到可验收的声明**

   成本跟踪同一参数下的分子多项式、公共分母及最大次数。先证单次线性组合的次数和位长，再乘 t 计入全部输出；t=0 返回空矩阵并跳过消元。

4. **逐层检查**

   在 `lean/` 下先运行 `lake env lean <新增证明文件的相对路径>`，确认当前子引理单独通过；把新增模块导入成果入口后运行 `lake build Q1.Section04_MinimalOrder.Subsection03_Construction.R04_03_02_Construction.Main`。 对最终声明用 `#check @声明名` 检查所有假设和量词，用 `#print axioms 声明名` 检查证明依赖。
