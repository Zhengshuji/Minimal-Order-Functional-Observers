# TODO_LEAN：05.03.01 固定行纤维

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/05_纤维几何与固定行模型/05.03_规定行模型与反例/05.03.01_固定行纤维.md`。

- 当前状态：**partial**
- 已形式化：5 行；待补：2 行

## 已形式化

- 固定行纤维 ｜ `Q1.Section05_FibreGeometry.Subsection03_FixedRows.R05_03_01_FixedRowFibre.FixedRowFibre` ｜ 完整
- 非空判据（含 ⊔ 形式） ｜ `同上` ｜ 完整
- 陪集结构 ｜ `同上` ｜ 完整
- 纤维方向与维数 ｜ `...FixedRowFibreDim` ｜ 完整
- 固定行模型的矩阵组装 ｜ `...FixedRowModel` / `pairColumns`、`pairColumns_mul` ｜ 部分（矩阵层）

## 待补的 Lean 内容

- 固定行模型（H_0、G_0、W_0）的实例化 ｜ — ｜ 未迁
- 固定行模型（H_0/G_0/W_0）的实例化 ｜ — ｜ 未形式化（registry 登记）

## registry 登记的缺口

- 固定行模型（H_0/G_0/W_0）的实例化

## 已知困难与边界（摘自 §4.1/§4.2）

- **Lean 覆盖是部分的（见 3.2）。** 抽象的固定行纤维（非空、陪集、维数 `finrank_fixedRowDir`）已完成；把 $H_0/G_0/W_0$ 代入的模型层陈述（结论 61 的 $G_0\in T^{r_0}$、$UZ''\subseteq U+T$）**未迁**。
- **只覆盖定理 28。** 定理 29（固定行谱因子、条件 $\dim\mathcal B_0<r$）在 05.03.02，不在本条；本条不含“逐点坏 $\implies$ 一致坏”。
- **退化情形未展开。** $r=0$（无自由行）与 $r_0=0$（退化为全自由）的情形本条未单独陈述；结论 61 按一般的 $r_0$、$r$ 给出。
- **不覆盖实设计。** 见 4.1。

## 验收标准

- `lake build Q1.Section05_FibreGeometry.Subsection03_FixedRows.R05_03_01_FixedRowFibre.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 从已有声明接续

将索引分成规定行和自由行，用 fixedRowFibre_nonempty_iff 分别处理规定行相容与各自由行见证。建立自由行的平移等价并调用 finrank_fixedRowDir，核对方向空间中规定行恒为零。
