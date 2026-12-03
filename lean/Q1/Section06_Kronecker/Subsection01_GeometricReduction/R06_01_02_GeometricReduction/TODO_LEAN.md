# TODO_LEAN：06.01.02 子丛表示与维数公式

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/06_Kronecker结构约化/06.01_几何约化/06.01.02_子丛表示与维数公式.md`。

- 当前状态：**partial**
- 已形式化：1 行；待补：1 行

## 已形式化

- 证明起点 ｜ `sectionDimension` ｜ 辅助声明已编译，主定理待证

## 待补的 Lean 内容

- 本条 ｜ — ｜ 未形式化（见审计记录）

## registry 登记的缺口

- registry 未单独登记可枚举缺口（或缺口已并入上节）。

## 已知困难与边界（摘自 §4.1/§4.2）

- 文档 §4 尚未给出具体边界；形式化时需补。

## 验收标准

- `lake build Q1.Section06_Kronecker.Subsection01_GeometricReduction.R06_01_02_GeometricReduction.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 从已有声明接续

入口为 `Q1.Section06_Kronecker.Subsection01_GeometricReduction.R06_01_02_GeometricReduction.Main`。

`sectionDimension` 给出本条的起点。用非负分裂次数列表表示核丛，每个 O(e) 的全局截面维数为 e+1；利用直和对列表归纳。几何步骤需在 P¹ 上验证两次截面满射及核丛分裂，最后以正合列维数相减。
