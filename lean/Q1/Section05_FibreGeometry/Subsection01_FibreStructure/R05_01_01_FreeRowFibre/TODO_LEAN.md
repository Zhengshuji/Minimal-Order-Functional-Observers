# TODO_LEAN：05.01.01 自由行纤维的仿射结构

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/Section05_FibreGeometry/Subsection01_FibreStructure/05.01.01_自由行纤维的仿射结构.md`。

- 当前状态：**partial**
- 已形式化：4 行；待补：2 行

## 已形式化

- 纤维 `{x ｜ x ∈ T ∧ x+y ∈ U}` ｜ `Q1.Section05_FibreGeometry.Subsection01_FibreStructure.R05_01_01_FreeRowFibre.Fibre`
- 非空判据 ｜ 同上 ｜ `fibre_nonempty_iff`
- 仿射结构（陪集） ｜ 同上 ｜ `fibre_eq_coset`
- 乘积纤维 ｜ 同上 ｜ `fibre_prod_nonempty_iff`、`fibre_prod_coset`

## 待补的 Lean 内容

- 结论 43（行对与可达集） ｜ — ｜ —
- 维数 $q\,a$ 与 $\mathcal F_U\cong\prod(U\cap T)$ ｜ — ｜ —

## registry 登记的缺口

- 结论 43（行对与可达集）未形式化
- 维数 q·a 与 F_U≅∏(U∩T) 未形式化

## 验收标准

- `lake build Q1.Section05_FibreGeometry.Main`（或对应 Section 入口）通过；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`check_structure.py`、`check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。
