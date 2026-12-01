# Lean 迁移台账

> 记录"哪一条旧声明被搬到了哪里、类型与证明有没有变化"。
> P1 阶段**没有迁移任何声明**；本文件先定字段，P2 起逐条填写。

## 一、字段

| 字段 | 含义 |
|---|---|
| 旧仓库 / commit | 来源（`q1-functional-observer` @ `77dcc30e` 等） |
| 旧文件 / 声明 | 原路径与完全限定名 |
| 新模块 / 声明 | `Q1.…` 下的新路径与新名字 |
| 类型变化 | 无 / 泛化 / 特化 / 等价改写（必须写理由） |
| 证明变化 | 无 / 改写（写理由：依赖变化、命名空间、去重） |
| 构建 | NotBuilt / LocalPass / CIPass / Failed |
| 公理 | Pending / Standard / ExtraAxiom |
| 日期 | 迁移日期 |

## 二、阶段进度

| 阶段 | 内容 | 状态 |
|---|---|---|
| P0 | 架构规范冻结（`docs/Lean/Lean架构规范.md`） | 完成 |
| P1 | 空工程、多目标、import 检查器、CI | 完成（构建见 `audit/lean/BUILD_REPORT.md`） |
| P2 | 00.01.01 试点迁移（含 C4 打包定理） | 未开始 |
| P3 | 00.01.02、00.01.03、00.02.01、00.02.02 | 未开始 |
| P4 | B01 / B02 / B03 按文档编号迁移 | 未开始 |
| P5 | B04 的 14 个活动模块 | 未开始 |

## 三、P2 的迁移清单（待执行）

| 旧文件 | 新位置（计划） | 说明 |
|---|---|---|
| `Core/LinearAlgebra/RankIdentity.lean` | `Q1.Core.LinearAlgebra.RankIdentity` | 规范实现；`CompressionIdentity.lean` 合并到此处 |
| `Core/LinearAlgebra/RankIdentityMatrix.lean` | `Q1.Core.Matrices.Rank` | 矩阵版；`Fin` 索引特化 |
| `Core/RowSpaces/RowSpaceAlgebraic.lean` | `Q1.Core.RowSpaces.Algebraic` | `rowSpace` 规范定义 |
| `Core/Subspaces/SubspaceQuotient.lean` | `Q1.Core.Subspaces.Quotient` | `rowSpan` 改为别名 |
| `PaperI/Model/Interface.lean` | `Q1.Models.*` + `Q1.B00_Common.L01.D01_Compression/Definitions` | 模型与成果分开 |
| `CompressionMatrix.lean` | `D01_Compression/{Algebraic,Spectral,Main}` | 拆成三个文件 |
| `KernelBasis.lean` | `D01_Compression/KernelBasis` | |
| `KernelLift.lean` | `D01_Compression/RealComplexBridge` | 与 `rank_map_ofReal_any` 一起 |
| `DecComplex.lean` 的 `rank_map_ofReal_any` | `Q1.Core.LinearAlgebra`（域扩张秩保持） | 提到 Core |

**P2 的验收**：C1–C7 每条都有 `#check` 与 `#print axioms` 记录；C4 有打包定理；构建状态由 CI 填写。

## 四、禁止事项

- 边迁移边改证明（先原样搬，编译通过后再规范）；
- 迁移后仍保留两个可编辑副本；
- 用 `axiom`/`sorry` 填补缺口；
- 在台账里写"已迁移"但没有构建记录。
