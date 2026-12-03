# TODO_LEAN：06.01.01 原始压缩与右块提取

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/Section06_Kronecker/Subsection01_GeometricReduction/06.01.01_原始压缩与右块提取.md`。

- 当前状态：**无 Lean 条目**
- 已形式化：0 行；待补：1 行

## 待补的 Lean 内容

- 本条 ｜ — ｜ 未形式化（见审计记录）

## 验收标准

- `lake build Q1.Section05_FibreGeometry.Main`（或对应 Section 入口）通过；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`check_structure.py`、`check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。
