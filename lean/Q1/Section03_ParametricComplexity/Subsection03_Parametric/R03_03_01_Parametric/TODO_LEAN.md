# TODO_LEAN：03.03.01 固定参数判定与 FPT 上界

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/03_参数化与复杂度/03.03_参数化与存在论/03.03.01_固定参数判定与 FPT 上界.md`。

- 当前状态：**partial**
- 已形式化：1 行；待补：1 行

## 已形式化

- 证明起点 ｜ `ChartIndex` ｜ 辅助声明已编译，主定理待证

## 待补的 Lean 内容

- 本条 ｜ — ｜ 未形式化（见审计记录）

## registry 登记的缺口

- registry 未单独登记可枚举缺口（或缺口已并入上节）。

## 已知困难与边界（摘自 §4.1/§4.2）

- **完全未形式化**：3.2 无 Lean 声明，结论 22/23 的界未机器检查。
- **上界而非实现**：$\exp\bigl(O(\ell^2\log(\ell+2))\bigr)\operatorname{poly}(\mathcal L)$ 是位操作上界，本条不给出实现或实测常数；$\beta\le8\times10^4\,n^9\mathcal L$ 的常数只为申报多项式，未优化。
- **条件性**：依赖 Renegar 型实代数判定后端；后端的实现与常数不在本条范围内。
- **参数化范围**：FPT 只对 $\ell$；$q$ 只进入 $\operatorname{poly}(\mathcal L)$，而 $\ell$ 可随 $n$ 增长，故不能读成对 $q$ 的 FPT。
- **只给上界**：不含硬度或最优性断言。

## 验收标准

- `lake build Q1.Section03_ParametricComplexity.Subsection03_Parametric.R03_03_01_Parametric.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 从已有声明接续

入口为 `Q1.Section03_ParametricComplexity.Subsection03_Parametric.R03_03_01_Parametric.Main`。

`ChartIndex` 给出本条的起点。先在补基坐标上枚举枢轴集，逐个构造带单位子阵的图卡。证明任一可行子空间有非零枢轴子式，再将两项秩条件与 Gram 证书接到同一图卡。零自由行与零秩需在枚举前处理，最后对分支数与每支位代价分别计数。
