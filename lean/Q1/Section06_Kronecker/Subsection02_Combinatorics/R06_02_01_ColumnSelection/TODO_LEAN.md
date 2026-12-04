# TODO_LEAN：06.02.01 固定分裂型的选列判据

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/06_Kronecker结构约化/06.02_组合判据与动态规划/06.02.01_固定分裂型的选列判据.md`。

- 当前状态：**partial**
- 待补：3 行


## 待补的 Lean 内容

- 结论 66 的完整选列判据（逐点 Hall + 最大紧集） ｜ — ｜ 未迁（需 `PinnedRado` 的 Rado/Hall 定理）
- 06.01.02 子丛表示与维数公式（未迁） ｜ — ｜ 未形式化（registry 登记）
- Rado 型完整选列判据（PinnedRado 未迁） ｜ — ｜ 未形式化（registry 登记）

## registry 登记的缺口

- 06.01.02 子丛表示与维数公式（未迁）
- Rado 型完整选列判据（PinnedRado 未迁）

## 已知困难与边界（摘自 §4.1/§4.2）

- 实施边界及验收见下节。

## 验收标准

- `lake build Q1.Section06_Kronecker.Subsection02_Combinatorics.R06_02_01_ColumnSelection.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 实施顺序

优先迁入旧 PinnedRado，使用现有 tight_union 与 hall_sup_of_tight 接逐点代表。全局充分性先固定通过的最大紧集，在非零主元图上取商。关系以精确非零支撑 J 重编号，归一化一个相关系数，消去至少 |J|+1 个参数。其余自由变量、频率及相关系数合计至多总参数数减一，用超越次数给出非零关系多项式。异常频率和无穷远分别从商 Hall 得非零子式条件。合并有限个因子后用有理点稠密性。验收要求列参数的存在量词在频率全称量词之前。

先在对应成果 Main 中验收中间声明的假设、量词和输出，再用 #print axioms 检查依赖。条件性声明保留实际未完成的几何或成本接口为显式假设，通过后同步登记正文覆盖表及 results.json。
