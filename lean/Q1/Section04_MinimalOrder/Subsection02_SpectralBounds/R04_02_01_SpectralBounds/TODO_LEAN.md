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
