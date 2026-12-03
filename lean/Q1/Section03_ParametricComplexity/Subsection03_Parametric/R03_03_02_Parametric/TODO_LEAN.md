# TODO_LEAN：03.03.02 存在论实数归属与判定时间界

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/03_参数化与复杂度/03.03_参数化与存在论/03.03.02_存在论实数归属与判定时间界.md`。

- 当前状态：**partial**
- 已形式化：1 行；待补：1 行

## 已形式化

- 证明起点 ｜ `threshold_iff_at_cap` ｜ 辅助声明已编译，主定理待证

## 待补的 Lean 内容

- 本条 ｜ — ｜ 未形式化（见审计记录）

## registry 登记的缺口

- registry 未单独登记可枚举缺口（或缺口已并入上节）。

## 已知困难与边界（摘自 §4.1/§4.2）

- **只给上界**：$\mathrm{DEC}(q)\in\exists\mathbb R$ 是上界一侧；$\exists\mathbb R$-困难性（$q1$）不在本条，且仍开放。
- **未形式化**：3.2 无 Lean 声明。
- **条件性**：结论 27 的两条时间界分别继承 03.02.01/03.03.01 的后端条件；本条自身不重证它们。
- **不声称 $\mathrm{OPT}\in\exists\mathbb R$**：Paper II 没有此断言，本条只到 $\mathrm{MINDEC}$。
- **常数非最优**：归约的规模 $O(n^3)$ 与析取支数 $n+1$ 只用于多项式时间，未优化。

## 验收标准

- `lake build Q1.Section03_ParametricComplexity.Subsection03_Parametric.R03_03_02_Parametric.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 从已有声明接续

入口为 `Q1.Section03_ParametricComplexity.Subsection03_Parametric.R03_03_02_Parametric.Main`。

`threshold_iff_at_cap` 给出本条的起点。把 P 实例化为自由行数的 DEC，cap 取原始范围内的 Q−r₀，并单独处理 Q<r₀。将固定阶的图卡多项式编码为存在实数公式，核对编码长度；两条判定时间界需分别给出统一算法及成本。
