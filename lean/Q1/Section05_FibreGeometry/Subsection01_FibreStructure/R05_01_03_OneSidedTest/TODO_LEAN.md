# TODO_LEAN：05.01.03 单边随机见证检验

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/05_纤维几何与固定行模型/05.01_纤维结构与谱判据/05.01.03_单边随机见证检验.md`。

- 当前状态：**partial**
- 已形式化：1 行；待补：1 行

## 已形式化

- 证明起点 ｜ `accept_sound` ｜ 辅助声明已编译，主定理待证

## 待补的 Lean 内容

- 结论 49、50 ｜ — ｜ 未形式化（本条缺口）

## registry 登记的缺口

- registry 未单独登记可枚举缺口（或缺口已并入上节）。

## 已知困难与边界（摘自 §4.1/§4.2）

- 本条完全未形式化。
- 结论 49 依赖 05.01.02 的判据与结论 50；后者需要 $K$ 是无限域（有限多个真子空间不能覆盖）。
- 该检验可作为独立的内层检验使用，但不构成完整的 DEC 判定过程。

## 验收标准

- `lake build Q1.Section05_FibreGeometry.Subsection01_FibreStructure.R05_01_03_OneSidedTest.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 从已有声明接续

入口为 `Q1.Section05_FibreGeometry.Subsection01_FibreStructure.R05_01_03_OneSidedTest.Main`。

`accept_sound` 给出本条的起点。取 D 为固定尺寸的 Sylvester 行列式。利用公共根证明 vanishes，再以不掉次的首成员排除特化退化。对可行纤维分别控制坏系数和坏特化点的网格计数，假设两个网格非空且独立抽取。
