# TODO_LEAN：05.03.01 固定行纤维

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/Section05_FibreGeometry/Subsection03_FixedRows/05.03.01_固定行纤维.md`。

- 当前状态：**partial**
- 已形式化：4 行；待补：1 行

## 已形式化

- 固定行纤维 ｜ `Q1.Section05_FibreGeometry.Subsection03_FixedRows.R05_03_01_FixedRowFibre.FixedRowFibre` ｜ `fixedRowFibre`、`mem_fixedRowFibre`
- 非空判据（含 `⊔` 形式） ｜ 同上 ｜ `fixedRowFibre_nonempty_iff`、`fixedRowFibre_nonempty_iff_sup`
- 陪集结构 ｜ 同上 ｜ `fixedRowFibre_eq_coset`
- 纤维方向与维数 ｜ `...FixedRowFibreDim` ｜ `fixedRowDir`、`finrank_fixedRowDir`

## 待补的 Lean 内容

- 固定行模型（`H_0`、`G_0`、`W_0`）的实例化 ｜ — ｜ —

## registry 登记的缺口

- 固定行模型（H_0/G_0/W_0）的实例化

## 验收标准

- `lake build Q1.Section05_FibreGeometry.Main`（或对应 Section 入口）通过；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`check_structure.py`、`check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。
