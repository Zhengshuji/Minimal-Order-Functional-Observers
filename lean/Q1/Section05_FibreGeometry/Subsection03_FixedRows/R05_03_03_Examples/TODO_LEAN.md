# TODO_LEAN：05.03.03 反例与边界实例（例 23–27）

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/05_纤维几何与固定行模型/05.03_规定行模型与反例/05.03.03_反例与边界实例.md`。

- 当前状态：**partial**
- 已形式化：1 行；待补：1 行

## 已形式化

- 证明起点 ｜ `example25_no_common_root` ｜ 辅助声明已编译，主定理待证

## 待补的 Lean 内容

- 例 23–27 ｜ — ｜ 未形式化（本条缺口）

## registry 登记的缺口

- registry 未单独登记可枚举缺口（或缺口已并入上节）。

## 已知困难与边界（摘自 §4.1/§4.2）

- 五例均未形式化；例 23–27 的精确计算目前只有纸面记录，原引用的 `verification/` 脚本不在本仓库。
- 例 24 依赖 $D(s)$ 的存在性；若要给出算法，需要显式计算结式。
- 这些例子是反例/边界实例，不构成一般定理；不得把它们当作 05.02.01/05.02.02 的替代证明。

## 验收标准

- `lake build Q1.Section05_FibreGeometry.Subsection03_FixedRows.R05_03_03_Examples.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 从已有声明接续

入口为 `Q1.Section05_FibreGeometry.Subsection03_FixedRows.R05_03_03_Examples.Main`。

`example25_no_common_root` 给出本条的起点。例 25 取文中的两个 1 阶子式并应用本引理，再验证相容性。例 23、24、26、27 分别建立显式矩阵，每次从最大子式给出 Bézout 证书或公共根；涉及闭性的例子还需证明参数族退化到所述极限点。
