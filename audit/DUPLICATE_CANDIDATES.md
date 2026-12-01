# 重复与近似重复的 Lean 候选

范围：`00.01.01` 的审计闭包 + 直接相邻模块。**本文件只登记与分级，不删除任何文件**；删除必须等引用替换完成（PR-2）。

分级：**完全重复**（陈述与假设逐字相同）／**推广重复**（一版是一版的推广）／**表示重复**（同一对象两种定义，已有 `rfl` 桥）／**层次不同**（不是重复，保留两版并加桥）。

## D1 完全重复：`RankIdentity.lean` 与 `CompressionIdentity.lean`

| 项 | `Core/LinearAlgebra/RankIdentity.lean` | `PaperI/Reduction/Compression/CompressionIdentity.lean` |
|---|---|---|
| 声明 | `restrictToKer`、`range_restrictToKer`、`kerRestrictEquiv`、`finrank_range_prod` | 同名四条，逐字相同 |
| import | `Mathlib.LinearAlgebra.FiniteDimensional.Lemmas` | `Mathlib`（更宽） |
| 使用方 | `RankIdentityMatrix`、`MainTheorems` | **只有** `MainTheorems` |

四个声明的名字、类型与证明文本一致（行号：`RankIdentity` L31/35/45/63，`CompressionIdentity` L32/36/46/64）。

**建议**：以 `Core/LinearAlgebra/RankIdentity.lean` 为规范实现（它在依赖链上）；`CompressionIdentity.lean` 在 PR-2 中改为一行 `import` 的兼容壳，或整体移除并在 `MainTheorems` 里改 import。**先替换引用，再删。**

## D2 推广重复：`rank_fromRows_add_map`

| 版本 | 位置 | 索引类型 |
|---|---|---|
| 原版 | `Core/LinearAlgebra/RankIdentityMatrix.lean:38` | `Fin m`、`Fin n`、`Fin p` |
| 推广版 | `PaperI/Reduction/Compression/CompressionMatrix.lean:46` | 任意 `Fintype` 类型 |

**建议**：保留 `CompressionMatrix` 的一般版并移入 `Core`（或让 `Core` 版本身一般化），`Fin` 版改为它的实例/别名。移动前先确认两版证明是否都依赖 `Fin` 的 `DecidableEq`。

## D3 推广重复：`rank_vstack_add_rank_mul`

| 版本 | 位置 | 说明 |
|---|---|---|
| `rank_vstack_add_rank_mul` | `Core/LinearAlgebra/RankIdentityMatrix.lean:74` | `Fin` 索引，假设用 `∀ v, P.mulVec v = 0 ↔ ∃ w, N.mulVec w = v` |
| `rank_vstack_add_rank_mul'` | `CompressionMatrix.lean:72` | 任意 `Fintype` 索引，带撇号 |

**建议**：同 D2——保留一般版，`Fin` 版作为特化。

## D4 表示重复：`rowSpace` 与 `rowSpan`

| 项 | 内容 |
|---|---|
| `rowSpace` | `Core/RowSpaces/RowSpaceAlgebraic.lean:24`，`Matrix m n K` |
| `rowSpan` | `Core/Subspaces/SubspaceQuotient.lean:23`，`Matrix n m K`（索引顺序不同） |
| 桥 | `rowSpace_eq_rowSpan`（`PaperI/Reduction/Attainability/Claims38.lean:63`），证明是 **`rfl`** |

`rfl` 说明两者定义展开后相同，只是命名与索引约定不同。

**建议**：统一到一个定义（保留 `rowSpace`），`rowSpan` 作为 `abbrev` 或带 `Fintype` 参数的兼容别名；`SubspaceQuotient` 模块有 9 个使用方（`rowSpan` 在其中），迁移时要逐个替换并跑编译。

## D5 层次不同（不是重复）：`compressedH` / `compressedHA`

| 版本 | 位置 | 抽象层 |
|---|---|---|
| 矩阵版 | `PaperI/Model/Interface.lean:57/62` | `H = L * N` 的具体矩阵 |
| 线性映射版 | `PaperI/Reduction/Compression/Compression.lean:26/30` | `compressedH L K0 : K0 →ₗ F` |

两者不能互相删除：前者服务于算法与证书（矩阵、可计算），后者服务于 `ker_compressed_iff` 这类抽象论证。**建议**：保留两版，新增一条桥（矩阵版等于线性映射版在标准基下的矩阵），并在文档中写清"哪一层用于哪类命题"。

## 处理顺序（PR-2 输入）

1. D1：改 `MainTheorems` 的 import，确认编译，再删除/壳化 `CompressionIdentity.lean`；
2. D2、D3：把一般版移入 `Core`，`Fin` 版改别名，跑全树编译；
3. D4：统一 `rowSpan` 的 9 个使用方，最后把 `rowSpace_eq_rowSpan` 从 `rfl` 改成定义相等；
4. D5：加桥，不删。

**禁止**：先删重复文件再修依赖；用 `axiom` 或 `abbrev` 掩盖类型不一致。
