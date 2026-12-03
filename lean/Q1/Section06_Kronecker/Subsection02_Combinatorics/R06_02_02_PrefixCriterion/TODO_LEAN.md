# TODO_LEAN：06.02.02 前缀判据

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/06_Kronecker结构约化/06.02_组合判据与动态规划/06.02.02_前缀判据.md`。

- 当前状态：**partial**
- 已形式化：3 行；待补：3 行

## 已形式化

- 嵌套族的交等于最小标签项 ｜ `Q1.Section06_Kronecker.Subsection02_Combinatorics.R06_02_02_PrefixCriterion.PinnedPrefix` ｜ 完整
- **Hall 型前缀判据** ｜ `同上` ｜ 完整
- 列形式（一般指标集） ｜ `...PinnedPrefixColumns` ｜ 完整

## 待补的 Lean 内容

- 结论 68 的计数形式（`c(e_j)≥j` 与 `g(e_j)=j ⇒ Σ=D_det`） ｜ — ｜ 未迁
- 结论 68 的 c(e_j)/g(e_j)/D_det 计数形式 ｜ — ｜ 未形式化（registry 登记）
- PinnedDP / PinnedMaxLast（DP 与最大末项压缩）未迁 ｜ — ｜ 未形式化（registry 登记）

## registry 登记的缺口

- 结论 68 的 c(e_j)/g(e_j)/D_det 计数形式
- PinnedDP / PinnedMaxLast（DP 与最大末项压缩）未迁

## 已知困难与边界（摘自 §4.1/§4.2）

- 文档 §4 尚未给出具体边界；形式化时需补。

## 验收标准

- `lake build Q1.Section06_Kronecker.Subsection02_Combinatorics.R06_02_02_PrefixCriterion.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 从已有声明接续

用列索引而非次数值集合记录重数，并对有序次数的初段应用 hall_iff_prefix_columns。一般点及例外频率分别计算秩，再合成为 c、g 和 D_det 的阈值供 DP 调用。
