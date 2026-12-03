# TODO_LEAN：04.02.02 紧性判据

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/04_最小阶与构造/04.02_谱下界与紧性/04.02.02_紧性判据.md`。

- 当前状态：**partial**
- 已形式化：1 行；待补：1 行

## 已形式化

- 证明起点 ｜ `graphWithInput` ｜ 辅助声明已编译，主定理待证

## 待补的 Lean 内容

- 本条 ｜ — ｜ 未形式化（见审计记录）

## registry 登记的缺口

- registry 未单独登记可枚举缺口（或缺口已并入上节）。

## 已知困难与边界（摘自 §4.1/§4.2）

- **不是多项式时间判定**：$(G,b)$ 的存在性是实代数可行性问题（$G$ 有 $a^2$ 个参数、$b$ 有 $a$ 个，条件是 $\forall\lambda$ 的秩等式），本条不声称多项式时间判定。
- **未形式化**：3.2 无 Lean 声明。
- **只是"下界精确"的刻画**：不声称下界对一切实例取到；$q_{\min}$ 与下界之差可以为正。
- **依赖 04.02.01**：下界一侧用其结论 37；去掉 $W_0\ne0$ 或 $a-s_0+1>0$ 时结论不适用。
- **不产生观测器**：$(G,b)$ 只是子空间描述，构造行块见 04.03.02。

## 验收标准

- `lake build Q1.Section04_MinimalOrder.Subsection02_SpectralBounds.R04_02_02_SpectralBounds.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 从已有声明接续

入口为 `Q1.Section04_MinimalOrder.Subsection02_SpectralBounds.R04_02_02_SpectralBounds.Main`。

`graphWithInput` 给出本条的起点。取 E 为 U₀+V₀ 的子类型。先证明此集合对加法及标量乘法封闭，并在 b≠0 时计算维数。正向从紧的 W 的一维垂直核选 b 和线性截面；反向用复化后的 PBH 满秩条件验证每个频率，再应用夹逼判据。

## Lean 实施框架

现有入口为 `Q1.Section04_MinimalOrder.Subsection02_SpectralBounds.R04_02_02_SpectralBounds.Main`。 可用声明包括 `graphWithInput`。 待证目标见[数学陈述与证明](<../../../../../docs/成果/04_最小阶与构造/04.02_谱下界与紧性/04.02.02_紧性判据.md>)的 §2.4 和 §3.1。

### 接口与表示

将 `graphWithInput` 提升为 `Submodule`，优先构造 `(h,α) ↦ (h,G h + α • b)` 的线性像。定理接口量化非零 `b`、线性 `G`、夹逼和每个复 `λ` 的像维数。

### 声明草图

下列是目标类型的草图。大写辅助谓词、数据类型和未绑定记号按上面的表示补齐，已有声明沿用现有签名。

```text
lower_bound_tight_iff (h₀ : W₀ ≠ ⊥) (ha : 0 < a+1-s₀) :
  tMin = some (a+1-s₀) ↔ ∃ b ≠ 0, ∃ G : E →ₗ[ℝ] E,
    SandwichConditions (graphSubmodule G b) ∧ ∀ z : ℂ, ComplexPBH G b z
```

### 证明顺序

紧时由谱下界得第一投影核恰一维。选线性截面与核基 `b`，证明原空间就是上述线性像。反向由 `b≠0` 得图像维数 `a+1`，把 `πλ` 的像化为复化的 `range(λI−G) ⊔ span{b}`，再调用最小阶下界。

### 验收

目标需含正下界及 `W₀≠⊥` 假设，保留复化后的全频率量词。

## 分步实现与验证

1. **先拆出可独立验证的引理**

   对紧性正向把第一投影限制到 W 并把目标缩到 U。由满射选线性右逆，`π₁(s h)=h`；将 `w-s(π₁ w)` 送入核。对一维核取非零基元素并写成 `(0,b)`，由二分量定义 `G`。

2. **衔接到本成果的核心证明**

   对反向直接定义 `LinearMap.range`，证明 `(h,α) ↦ (h,Gh+α•b)` 单射：第一坐标推出 h=0，第二坐标用 `smul_eq_zero` 与 b≠0 推出 α=0。由像维数等于源维数得 a+1。

3. **收束到可验收的声明**

   复谱计算先展开 `πλ(h,Gh+αb)`，再分解 `range(λI-G) ⊔ span{b}`，逆向取两个分量见证并把 α 的符号转回。接入 `04.02.01` 的已证下界比较。

4. **逐层检查**

   在 `lean/` 下先运行 `lake env lean <新增证明文件的相对路径>`，确认当前子引理单独通过；把新增模块导入成果入口后运行 `lake build Q1.Section04_MinimalOrder.Subsection02_SpectralBounds.R04_02_02_SpectralBounds.Main`。 对最终声明用 `#check @声明名` 检查所有假设和量词，用 `#print axioms 声明名` 检查证明依赖。
