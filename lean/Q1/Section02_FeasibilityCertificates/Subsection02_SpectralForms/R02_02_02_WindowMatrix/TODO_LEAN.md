# TODO_LEAN：02.02.02 次数窗口矩阵

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/Section02_FeasibilityCertificates/Subsection02_SpectralForms/02.02.02_次数窗口矩阵.md`。

- 当前状态：**complete**
- 已形式化：7 行；待补：0 行

## 已形式化

- 窗口矩阵 `Z`（行 `(i,j)`，列 `t`） ｜ `Q1.Section02_FeasibilityCertificates.Subsection02_SpectralForms.R02_02_02_WindowMatrix.Auxiliary` ｜ `windowMatrix`、`windowMatrix_apply`、`windowMatrix_row`
- 次数记账 `deg(λ^j f_i) ≤ 2ω−1` ｜ 同上 ｜ `natDegree_X_pow_mul_le`
- `row Z` = 各平移窗口的张成 ｜ 同上 ｜ `rowSpace_windowMatrix_eq_span_shift`
- 前向：可达窗口在 `row Z` 中 ｜ 同上 ｜ `toFn_sum_mem_rowSpace`、`exists_vecMul_windowMatrix`
- 后向：`Z` 的每行都是可达窗口 ｜ 同上 ｜ `row_mem_windowSet`
- **结论 12**（集合形式 + 成员形式） ｜ 同上 ｜ `rowSpace_windowMatrix_eq_windowSet`、`mem_rowSpace_iff_exists_window`
- 窗口映射在 `deg < 2ω` 上单射 ｜ 同上 ｜ `toFn_injective_of_natDegree_lt`、`toFn_injOn_degree_lt_two_mul`

## 待补的 Lean 内容

- 3.2 表未列出逐条缺口；见 registry 的 missing 与 §4.2。

## 验收标准

- `lake build Q1.Section05_FibreGeometry.Main`（或对应 Section 入口）通过；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`check_structure.py`、`check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。
