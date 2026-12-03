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

## Lean 实施框架

现有入口为 `Q1.Section05_FibreGeometry.Subsection03_FixedRows.R05_03_01_FixedRowFibre.Main`。 可用声明包括 `fixedRowFibre_nonempty_iff`、`fixedRowFibre_eq_coset`、`finrank_fixedRowDir`。 待证目标见[数学陈述与证明](<../../../../../docs/成果/05_纤维几何与固定行模型/05.03_规定行模型与反例/05.03.01_固定行纤维.md>)的 §2.4 和 §3.1。

### 接口与表示

已有 `pairColumns_mul`、`fixedRowFibre_nonempty_iff` 和维数引理。补一个矩阵版本，把规定行与自由行两组约束投影到对应子类型。

### 声明草图

下列是目标类型的草图。大写辅助谓词、数据类型和未绑定记号按上面的表示补齐，已有声明沿用现有签名。

```text
fixed_row_matrix_spec : MatrixFibreMember H H_A ↔
  FixedBlockCompatible H₀ H_A₀ ∧ ∀ i : Fin r, freeRows i ∈ fibre T U (shift i)
```

### 证明顺序

用 `Matrix.fromRows` 和 `Sum` 行索引组装 `H`、`H_A`；固定块给出常量约束，自由块用抽象陪集判据。将原点平移后只剩自由行方向，传给 `fixedRowDirEquiv` 与 `finrank_fixedRowDir`。

### 验收

以 `r=0` 验证模型仍保留全部规定行条件。维数只能乘自由行数。

## 分步实现与验证

1. **先拆出可独立验证的引理**

   先使用 `pairColumns_mul` 将配对列矩阵乘积拆成两个乘积。定义规定行块和自由行块，用 `Sum.inl`、`Sum.inr` 的 simp 引理从 `Matrix.fromRows` 直接取各自行。

2. **衔接到本成果的核心证明**

   把规定块条件写成 `And` 的第一项，第二项再逐自由行调用 `mem_fixedRowFibre`。逆向按行索引 `cases i`，最后用 `Matrix.ext` 恢复原等式。

3. **收束到可验收的声明**

   对差分证明规定块严格为零，然后用现有 `fixedRowDirEquiv` 的正反映射；`finrank_fixedRowDir` 直接给出 r 倍维数，零自由行可用 `Fin.elim0` 检查。

4. **逐层检查**

   在 `lean/` 下先运行 `lake env lean <新增证明文件的相对路径>`，确认当前子引理单独通过；把新增模块导入成果入口后运行 `lake build Q1.Section05_FibreGeometry.Subsection03_FixedRows.R05_03_01_FixedRowFibre.Main`。 对最终声明用 `#check @声明名` 检查所有假设和量词，用 `#print axioms 声明名` 检查证明依赖。
