# TODO_LEAN：03.03.01 固定参数判定与 FPT 上界

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/03_参数化与复杂度/03.03_参数化与存在论/03.03.01_固定参数判定与 FPT 上界.md`。

- 当前状态：**partial**
- 待补：1 行


## 已完成

- `ChartIndex` 的基本界：`t_le_m`、`t_le_r`、`t_le_two_ell`、`rank_pos`、`rank_le_ell`。
- 仍缺：`chartMatrix`、`chartCompatible`、`chartFormula` 及 `chart_sat_iff_dec`；这些需要先把图卡的显式系数与存在公式定义出来，属于难项。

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

## Lean 实施框架

现有入口为 `Q1.Section03_ParametricComplexity.Subsection03_Parametric.R03_03_01_Parametric.Main`。 可用声明包括 `ChartIndex`。 待证目标见[数学陈述与证明](<../../../../../docs/成果/03_参数化与复杂度/03.03_参数化与存在论/03.03.01_固定参数判定与 FPT 上界.md>)的 §2.4 和 §3.1。

### 接口与表示

基于 `ChartIndex` 增加 `chartMatrix`、`chartCompatible`、`chartFormula`，规范写成 `DEC ↔ earlyAccept ∨ ∃ chart, ∃ y x, chartFormula chart y x`。

### 声明草图

下列是目标类型的草图。大写辅助谓词、数据类型和未绑定记号按上面的表示补齐，已有声明沿用现有签名。

```text
chart_sat_iff_dec : DECOriginal input (r₀+r) ↔
  EarlyAccept input r ∨ ∃ chart : ChartIndex m r ell, ∃ y x, ChartFormula chart y x
```

### 证明顺序

先处理 `r=0`、`W₀=⊥`、`W₀ ⊄ V` 和允许阶范围。用 `V/W₀` 的任意子空间基选非零子式正规化得到枢轴图卡，乘 `E_Q` 后拼 `E₀`。使用实际 `ω` 的秩条件与 Gram 证书给双向证明。按 `t(m'-t)+2ω` 个变量与图卡数单独给后端成本界。

### 验收

验收正向从矩阵推出至少一个可枚举图卡，反向给出恰有 `r` 行的设计。`t=0` 的空枢轴应可枚举。

## 分步实现与验证

1. **先拆出可独立验证的引理**

   先给 `chartMatrix` 的两条 simp 规则，枢轴列必须是单位列，自由列通过补集的有限等价取得 Y 的坐标。补集大小用枢轴 `Finset.card` 的证书。行列重编号用 `Matrix.reindex`，避免后续大量 `Fin.cast`。

2. **衔接到本成果的核心证明**

   构造两个引理：每个 t 维子空间选基矩阵及非零枢轴；任一图卡点所张子空间维数为 t。正向先到 `V/W₀` 再正规化，反向以独立单位列恢复维数，然后把 Gram 证书和秩一致证书实际代入。

3. **收束到可验收的声明**

   对前置分支做 `by_cases`，在非退化分支得到 `m'` 和正秩。用两个有限索引类型的基数计算变量数，避免手算约束编码与实际系统的变量不一致。

4. **逐层检查**

   在 `lean/` 下先运行 `lake env lean <新增证明文件的相对路径>`，确认当前子引理单独通过；把新增模块导入成果入口后运行 `lake build Q1.Section03_ParametricComplexity.Subsection03_Parametric.R03_03_01_Parametric.Main`。 对最终声明用 `#check @声明名` 检查所有假设和量词，用 `#print axioms 声明名` 检查证明依赖。
