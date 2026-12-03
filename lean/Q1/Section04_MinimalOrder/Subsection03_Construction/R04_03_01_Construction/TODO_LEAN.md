# TODO_LEAN：04.03.01 判定接口与最小阶二分

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/04_最小阶与构造/04.03_判定接口与构造/04.03.01_判定接口与最小阶二分.md`。

- 当前状态：**partial**
- 已形式化：1 行；待补：1 行

## 已形式化

- 证明起点 ｜ `bisectStep` ｜ 辅助声明已编译，主定理待证

## 待补的 Lean 内容

- 本条 ｜ — ｜ 未形式化（见审计记录）

## registry 登记的缺口

- registry 未单独登记可枚举缺口（或缺口已并入上节）。

## 已知困难与边界（摘自 §4.1/§4.2）

- **接口而非算法**：本条的界以判定子程序 $\mathrm{DEC}^{\mathrm{orig}}$ 及其代价 $T(q)$ 为参数；不重证 $T$，也不给出实现。
- **G5 只服务窗口**：去掉 G5 后 $n_0-p$ 上界失效；$q_0$ 仍是代数下界。
- **构造依赖表示**：结论 39(2) 要求 $W$ 以精确实代数描述给出；找到这样的 $W$ 是 04.03.02 的采样步骤，本条不包含。
- **未形式化**：3.2 无 Lean 声明。
- **不声称最优**：$O(\log(\ell+2))$ 是二分调用次数，未优化常数；每次调用的代价完全由 $T(q)$ 决定。

## 验收标准

- `lake build Q1.Section04_MinimalOrder.Subsection03_Construction.R04_03_01_Construction.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 从已有声明接续

入口为 `Q1.Section04_MinimalOrder.Subsection03_Construction.R04_03_01_Construction.Main`。

`bisectStep` 给出本条的起点。先判空区间与最大允许阶是否可行。在含首个可行值的闭区间上使用 bisectStep；用 DEC 单调性实例化已证的 `bisectStep_preserves_minimum`，保证首个可行值仍在新区间，再由 midpoint_bounds 建立区间长度递减。调用计数要证明每次长度至少减半。

- 先判空区间与最大允许阶是否可行。在含首个可行值的闭区间上使用 bisectStep；用 DEC 单调性证明首个可行值仍在新区间，再由 midpoint_bounds 建立区间长度递减。调用计数要证明每次长度至少减半。
