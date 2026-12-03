# TODO_LEAN：05.02.01 坏集的代数刻画与固定谱因子

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/05_纤维几何与固定行模型/05.02_坏集与分层几何/05.02.01_坏集的代数刻画与固定谱因子.md`。

- 当前状态：**partial**
- 已形式化：1 行；待补：3 行

## 已形式化

- 证明起点 ｜ `uniform_implies_pointwise` ｜ 辅助声明已编译，主定理待证

## 待补的 Lean 内容

- 结论 51（每点坏） ｜ — ｜ 未形式化（本条缺口）
- 结论 52（系数判据） ｜ — ｜ 未形式化（本条缺口）
- 结论 53（固定谱因子） ｜ — ｜ 未形式化（本条缺口）

## registry 登记的缺口

- registry 未单独登记可枚举缺口（或缺口已并入上节）。

## 已知困难与边界（摘自 §4.1/§4.2）

- 三条结论均未形式化。
- 结论 53 的 incidence 维数论证是本 Section 的核心长证明；合并/改写时不得压缩。
- 结论 52 的 $q_{I,m}$ 依赖子式的具体展开，换基或换坐标会改变多项式族，但公共根的存在性不变。

## 验收标准

- `lake build Q1.Section05_FibreGeometry.Subsection02_BadSets.R05_02_01_BadSetAlgebra.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 从已有声明接续

入口为 `Q1.Section05_FibreGeometry.Subsection02_BadSets.R05_02_01_BadSetAlgebra.Main`。

`uniform_implies_pointwise` 给出本条的起点。令 F 为非空相容纤维、K=ℂ，drops 表示所有最大子式消失。将子式按纤维变量展开以建立一致坏的系数判据。困难方向需使用 q>d′ 及共通方向假设，证明公共因子与纤维参数无关，再选其复根。
