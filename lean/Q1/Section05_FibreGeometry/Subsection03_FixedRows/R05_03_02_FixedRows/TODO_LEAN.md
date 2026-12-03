# TODO_LEAN：05.03.02 固定行谱因子

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/05_纤维几何与固定行模型/05.03_规定行模型与反例/05.03.02_固定行谱因子.md`。

- 当前状态：**partial**
- 已形式化：1 行；待补：1 行

## 已形式化

- 证明起点 ｜ `fixedIncidence` ｜ 辅助声明已编译，主定理待证

## 待补的 Lean 内容

- 本条 ｜ — ｜ 未形式化（见审计记录）

## registry 登记的缺口

- registry 未单独登记可枚举缺口（或缺口已并入上节）。

## 已知困难与边界（摘自 §4.1/§4.2）

- **Lean 覆盖：无（见 3.2）。** 本条只有纸面证明；05.03.01 的模型层实例化（$H_0/G_0/W_0$ 的代入、$G_0\in T^{r_0}$、$UZ''\subseteq U+T$）尚未迁入 Lean，故定理 29 的形式化以其为前提。
- **未形式化的两个关键步骤。** (i) 维数估计 $\dim\mathcal I^\circ\le\dim\mathcal B_0+r(a-1)<r+r(a-1)=ra$（末步用 $\dim\mathcal B_0<r$）；(ii) “下降到常数”（清分母得 $G=Dg$，再用“固定次数的首一多项式整除固定多项式只有有限种”）——两者都只有 3.1 的纸面论证。
- **只陈述一个方向。** 本条只给“逐点坏 $\implies$ 一致坏”；反向不在本条陈述范围内。
- **前提依赖。** 结论 62 以 05.03.01 的固定行纤维非空为前提，纤维为空的情形不覆盖；实设计不在范围（见 4.1）。

## 验收标准

- `lake build Q1.Section05_FibreGeometry.Subsection03_FixedRows.R05_03_02_FixedRows.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 从已有声明接续

入口为 `Q1.Section05_FibreGeometry.Subsection03_FixedRows.R05_03_02_FixedRows.Main`。

`fixedIncidence` 给出本条的起点。把 P 实例化为固定行约化铅笔。这里 v 是非零代表元；证明对非零标量不变后才下降到射影空间。用射影关联簇的维数严格小于自由行数排除移动根，再推出一致坏。维数假设必须在射影化后使用。

## Lean 实施框架

现有入口为 `Q1.Section05_FibreGeometry.Subsection03_FixedRows.R05_03_02_FixedRows.Main`。 可用声明包括 `fixedIncidence`。 待证目标见[数学陈述与证明](<../../../../../docs/成果/05_纤维几何与固定行模型/05.03_规定行模型与反例/05.03.02_固定行谱因子.md>)的 §2.4 和 §3.1。

### 接口与表示

`fixedIncidence` 用非零代表元。建立对非零标量不变后下降到射影点，再用 `dim(fixedIncidence) < r` 入参陈述固定行谱因子。

### 声明草图

下列是目标类型的草图。大写辅助谓词、数据类型和未绑定记号按上面的表示补齐，已有声明沿用现有签名。

```text
fixed_spectral_factor (hdim : projectiveDim fixedIncidence < r)
    (hnonempty : fixedFibre.Nonempty) :
  (∀ y ∈ fixedFibre, ∃ z : ℂ, Drops y z) → ∃ z : ℂ, ∀ y ∈ fixedFibre, Drops y z
```

### 证明顺序

固定铅笔先约化到 `d′` 列。对移动方向计算自由变量纤维余维 `r`，得到投影像不稠密。其余核方向给与自由参数无关的频率，频率有限性来自首项非零的子式。最后用不可约性统一频率。

### 验收

维数必须用射影化后的关联簇，向量代表的刻画要排除零向量。保持规定行矩阵不参与随机自由参数。

## 分步实现与验证

1. **先拆出可独立验证的引理**

   在 `fixedIncidence` 先证 `(α,v)` 对非零标量缩放不变：矩阵 `mulVec` 线性，第二分量非零用 `smul_ne_zero` 或 `smul_eq_zero`。使用商归纳把谓词下降到射影空间。

2. **衔接到本成果的核心证明**

   把关联集按移动方向非零的坐标开集分片。给每个开片一条明确的纤维方程，每个自由行解一坐标，规定行只限制基。需要严格维数界时显式把基限制到规定行关联集，采用题设的射影维数。

3. **收束到可验收的声明**

   从投影像之外的参数点抽取固定坏频率，再用固定首项与有限并不可约性统一。先证条件版定理并把实际关联集维数证书作为后续接口。

4. **逐层检查**

   在 `lean/` 下先运行 `lake env lean <新增证明文件的相对路径>`，确认当前子引理单独通过；把新增模块导入成果入口后运行 `lake build Q1.Section05_FibreGeometry.Subsection03_FixedRows.R05_03_02_FixedRows.Main`。 对最终声明用 `#check @声明名` 检查所有假设和量词，用 `#print axioms 声明名` 检查证明依赖。
