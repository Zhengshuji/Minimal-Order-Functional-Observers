# TODO_LEAN：05.01.03 单边随机见证检验

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/Section05_FibreGeometry/Subsection01_FibreStructure/05.01.03_单边随机见证检验.md`。

- 当前状态：**无 Lean 条目**
- 已形式化：0 行；待补：1 行

## 待补的 Lean 内容

- 结论 49、50 ｜ — ｜ —

## 已知困难与边界（摘自 §4.2）

- **单边而非判定.** 坏纤维上永不接受，但"不接受"不等于"坏"（可能只是没有找到见证）。坏情形的判定是公开问题。
- **概率界只对可行纤维.** 坏纤维的接受概率为零，此时界是空洞的。
- **网格大小依赖.** $|S|$、$|S_c|$ 必须显式给定；失败概率随网格增大而下降，但未给出选取网格的复杂度。
- **$d'=0$** 时 Sylvester 矩阵退化，本条不覆盖该情形。
- 本条完全未形式化。
- 结论 49 依赖 05.01.02 的判据与结论 50；后者需要 $K$ 是无限域（有限多个真子空间不能覆盖）。

## 验收标准

- `lake build Q1.Section05_FibreGeometry.Main`（或对应 Section 入口）通过；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`check_structure.py`、`check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。
