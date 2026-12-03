# TODO_LEAN：04.02.01 谱下界

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/04_最小阶与构造/04.02_谱下界与紧性/04.02.01_谱下界.md`。

- 当前状态：**partial**
- 已形式化：1 行；待补：1 行

## 已形式化

- 证明起点 ｜ `extension_lower_bound` ｜ 辅助声明已编译，主定理待证

## 待补的 Lean 内容

- 本条 ｜ — ｜ 未形式化（见审计记录）

## registry 登记的缺口

- registry 未单独登记可枚举缺口（或缺口已并入上节）。

## 已知困难与边界（摘自 §4.1/§4.2）

- **只给下界**：本条不判定下界何时取到；紧性判据见 04.02.02，且后者本身不是多项式时间判定。
- **未形式化**：3.2 无 Lean 声明。
- **依赖结构界**：结论 37 依赖 00.03.01 的结论 6（$\lambda=0$ 处 $\pi_0$）与结论 7（$\omega+1\le\dim W$）；下界完全由这两条结构界给出。
- **不涉及构造**：下界不产生观测器；构造见 04.03.02。
- **常数**：下界是精确的整数表达式，无隐含常数；但只与 $q_0$ 逐点比较，不给出二者的统一最优界。

## 验收标准

- `lake build Q1.Section04_MinimalOrder.Subsection02_SpectralBounds.R04_02_01_SpectralBounds.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 从已有声明接续

入口为 `Q1.Section04_MinimalOrder.Subsection02_SpectralBounds.R04_02_01_SpectralBounds.Main`。

`extension_lower_bound` 给出本条的起点。从 W 的两投影包含 U₀、V₀ 推出第一条秩界；用非零 W₀ 和复谱条件排除投影与 W 等维，得到严格上界。代入本引理，再通过最小阶定理把 t 换为自由行数。

第一条秩界必须同时使用 (5a) 的投影包含关系；(5b) 在 λ=0 仅给出维数相等。

## Lean 实施框架

现有入口为 `Q1.Section04_MinimalOrder.Subsection02_SpectralBounds.R04_02_01_SpectralBounds.Main`。 可用声明包括 `extension_lower_bound`。 待证目标见[数学陈述与证明](<../../../../../docs/成果/04_最小阶与构造/04.02_谱下界与紧性/04.02.01_谱下界.md>)的 §2.4 和 §3.1。

### 接口与表示

目标先写成 `a ≤ ω ∧ ω < s₀ + t` 的空间引理，最终以 `extension_lower_bound` 得到 `a+1-s₀ ≤ t`。

### 声明草图

下列是目标类型的草图。大写辅助谓词、数据类型和未绑定记号按上面的表示补齐，已有声明沿用现有签名。

```text
spectral_extension_bounds (h₀ : W₀ ≠ ⊥) (hW : FeasibleSpace W) (h : W₀ ≤ W) :
  a ≤ ω ∧ ω < s₀ + t
```

### 证明顺序

由 `W₀ ≤ W` 对两个投影取像。`λ=0` 给同维，(5a) 给包含，二者才推出投影相等。`W₀ ≠ ⊥` 保证 `ω>0`，可调用复结构下界。最后把商维数相加等式代入，并从可行见证的下界推出最小阶。

### 验收

确认 `W₀=⊥` 不套正维结论，且对 `Nat` 减法采用 `a+1-s₀` 的截断语义。

## 分步实现与验证

1. **先拆出可独立验证的引理**

   先令 U 为共同投影，用 `Submodule.map_mono` 分别从 W₀ 取两投影，`sup_le` 合并。通过 `Submodule.finrank_mono` 得 a≤ω，避免用块矩阵秩重复证明。

2. **衔接到本成果的核心证明**

   设 ω=0，结构上界推出 `finrank W=0`，再由零维子空间为底矛盾于 `W₀≠⊥`。若已有 `structure_bound` 的非零输入形式，直接用 `h₀` 和 `h₀W` 推出 `W≠⊥`。

3. **收束到可验收的声明**

   用维数加法等式把 `finrank W` 改成 `s₀+t`，最后精确调用 `extension_lower_bound`。最小阶结论按 `Option` 有/无见证拆分。

4. **逐层检查**

   在 `lean/` 下先运行 `lake env lean <新增证明文件的相对路径>`，确认当前子引理单独通过；把新增模块导入成果入口后运行 `lake build Q1.Section04_MinimalOrder.Subsection02_SpectralBounds.R04_02_01_SpectralBounds.Main`。 对最终声明用 `#check @声明名` 检查所有假设和量词，用 `#print axioms 声明名` 检查证明依赖。
