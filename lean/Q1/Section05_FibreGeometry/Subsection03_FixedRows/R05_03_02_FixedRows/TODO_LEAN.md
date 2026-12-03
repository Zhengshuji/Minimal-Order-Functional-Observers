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
