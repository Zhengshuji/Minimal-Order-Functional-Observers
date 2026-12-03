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
