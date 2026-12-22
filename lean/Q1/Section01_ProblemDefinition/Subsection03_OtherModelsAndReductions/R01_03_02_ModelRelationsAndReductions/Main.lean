import Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.R01_03_02_ModelRelationsAndReductions.Definitions
import Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.R01_03_02_ModelRelationsAndReductions.Statements
import Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.R01_03_02_ModelRelationsAndReductions.Proofs.Equivalence
import Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.R01_03_02_ModelRelationsAndReductions.Proofs.Complexity

/-!
# 01.03.02 模型关系与规约

## 阅读顺序
1. `Definitions.lean`：模型归约、实例类型、有理数据、编码与 `PolyModelReduction`。
2. `Statements.lean`：7 个正文目标的独立命题（定理名加 `_statement`）。
3. `Proofs/Equivalence.lean`：模型包含关系与三个语义等价目标。
4. `Proofs/Complexity.lean`：固定维度的有理层多项式时间证书目标。
5. `Internal/`：编码、位长、机器证书与辅助归约构造。

## 正文对应
* 01.03.02.1 — feasibleSet_inclusion
* 01.03.02.2 — ModelReduction, ModelEquiv, PolyModelReduction
* 01.03.02.3 — io_equiv_full, rat_io_equiv_full_poly
* 01.03.02.4 — full_equiv_slot, rat_full_equiv_slot_poly
* 01.03.02.5 — onlySlotNeeded, rat_onlySlotNeeded_poly

## Internal 模块职责
- `StackRows`：行堆叠、行置换与把 C 并入行块时的秩条件。
- `Stack`：堆叠/取回还原与逐行数模型等价。
- `Accept`：最小自由行数、可接受解集与堆叠的关系。
- `Equivalence`：实例映射、映射证书与语义归约构造。
- `RationalModel`：有理层的实例映射、语义归约和可接受性关系。
- `BitLength`：位长与规模引理。
- `Encoding`：编码长度、解码往返、实例编码单射。
- `InstanceEncoding`：机器证书、运行界、打包单射。
- `Complexity`：`PolyModelReduction` 实例构造。

## 状态与缺口
- 语义层：完整。
- 复杂度层：每个固定 `(n,p,r0)` 的有理层 TM2 证书已实现；跨维度统一 Sigma 包装未实现（见成果文档 §5 的 G1）。
- 量词：`rat_*_poly` 是 `∀ n p r0, Nonempty (PolyModelReduction ...)`，不是 `∃ M P, ∀ n p r0`。
-/
