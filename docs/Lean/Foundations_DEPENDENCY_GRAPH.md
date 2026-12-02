# Foundations 依赖审计（2026-12-02）

> 对象：`00.01.01`–`00.03.02` 七项成果。本文档只记录**依赖事实与证据**，不改数学陈述。
> 证据来源：① Lean 文件的实际 `import`；② 证明正文中对其余成果声明的引用（按声明名扫描）；
> ③ 文档第 5 节；④ `docs/成果/索引.md` 的 L 与“证明依赖”列。
> 脚本：`scripts/lean/foundations_deps.py`（可重复运行）。

## 1. 三类关系（本文档的分离标准）

| 类型 | 定义 | 判据 |
|---|---|---|
| **数学证明依赖** | 当前成果的证明（或 Claim 陈述）实际使用了另一成果的**命题/引理** | 证明正文出现该声明名的使用（不是仅 `open`） |
| **定义/接口依赖** | 只使用另一成果提供的**定义、记号或类型** | 只出现定义名（如 `rowSpace`、`DEC`），不出现其定理 |
| **应用关系** | 该成果在研究问题中的使用场景、后续用途 | 只出现在文档第 5.2 节或索引的“后续应用”，Lean 中无引用 |

Lean 的 `import` 只是工程实现：它同时包含以上三类，不能当作数学依赖的证据。

## 2. 定义归属（唯一权威来源）

| 定义 | 所属成果 | 被谁使用 |
|---|---|---|
| `rawAlgebraic`、`rawSpectral`、`compressedAlgebraic`、`compressedSpectral`、`SpectralCondition` | 00.01.02 `Definitions.lean` | 01.01.01、00.02.02、00.03.01、00.03.02 |
| `rowSpace`、`rowSpace_fromRows`、`rank_eq_finrank_rowSpace`、`rank_fromRows_eq_rank_iff`、`rank_fromRows_comm`、`finrank_sup_eq_iff_le` | 00.01.02 `RowSpace.lean` | 01.01.01、00.02.02、00.03.01、00.03.02、DEC 的 4 个模块 |
| `DEC` | 01.01.01 `Definitions.lean` | 01.01.01（仅本成果） |
| `pairMap` | **两处重复**：00.01.01（`E →ₗ F × G`，一般）与 00.02.01（`E →ₗ F × F`，特例） | 各自内部 |
| `freePairSpace`、`kappaObs` | 00.02.01 | 00.02.01 |
| `pairRowSpace`、`pi1`、`pi2`、`piLam` | 00.03.01 | 00.03.02 |
| `rowSpace_mul_le` | 00.02.02 `Auxiliary.lean`（通用矩阵行空间引理） | 00.03.02 `Projection.lean` |

## 3. 数学证明依赖图（claim 级）

```mermaid
graph LR
  A[00.01.01 秩恒等式] --> B[00.01.02 压缩判据]
  B --> C[01.01.01 阶数单调性]
  B --> E[00.02.02 子空间夹逼]
  B --> F[00.03.01 条件的行空间形式]
  F --> G[00.03.02 结构界]
  E -->|rowSpace_mul_le| G
  D[00.02.01 可达行对]:::ind
  classDef ind fill:#fff,stroke:#999,stroke-dasharray:4 4
```

说明：

- `D`（00.02.01）在证明上**独立**：其 Lean 文件没有任何对其他成果的引用（只有自身 `Main`/`Auxiliary`）。
- 指向 `B` 的边是“定义 + 通用行空间引理”级，不是 `B` 的 Main Theorem（见 §4 的边证据）。
- `E` 不在 `C` 或 `F` 的证明路径上；`E` 只通过 `rowSpace_mul_le` 影响 `G`。

## 4. 边证据

| 边 | 使用的声明 | 文件:行 | 依赖类型 |
|---|---|---|---|
| 00.01.01 → 00.01.02 | `rank_fromRows_add_map`（两处） | `Algebraic.lean:54,68` | 数学证明 |
| 00.01.01 → 00.01.02 | `rank_fromRows_eq_rank_add_rank_mul` | `Auxiliary.lean:24` | 数学证明 |
| 00.01.02 → 01.01.01 | `rawAlgebraic`、`rawSpectral`（定义） | `Monotonicity/Definitions.lean`、`Auxiliary.lean` | 定义 |
| 00.01.02 → 01.01.01 | `rowSpace`、`rowSpace_fromRows`、`rank_eq_finrank_rowSpace`、`rank_fromRows_eq_rank_iff` | `Monotonicity/Auxiliary.lean` | 通用引理 |
| 00.01.02 → 00.02.02 | `rowSpace`、`rowSpace_fromRows`、`rank_eq_finrank_rowSpace` | `Sandwich/Auxiliary.lean` | 通用引理（无 `rawAlgebraic` 使用） |
| 00.01.02 → 00.03.01 | `rawAlgebraic`、`compressedAlgebraic`、`rawSpectral`、`compressedSpectral` | `RowSpaceForm/Auxiliary.lean` | 定义 |
| 00.01.02 → 00.03.01 | `rowSpace`、`rank_fromRows_eq_rank_iff`、`rank_eq_finrank_rowSpace` | 同上 | 通用引理 |
| 00.03.01 → 00.03.02 | `pi1`、`pi2`、`piLam` | `StructureBound/Auxiliary.lean`、`Bound.lean`、`Main.lean` | 数学证明（核心） |
| 00.02.02 → 00.03.02 | `rowSpace_mul_le` | `Projection.lean:38` | 数学证明（单条通用引理） |
| 00.01.02 → 00.03.02 | `rowSpace`、`compressedAlgebraic`、`compressedSpectral` | `Projection.lean:14` 等 | 定义/通用引理 |

## 5. Lean 工程依赖（实际 import）

| 成果 | import 的项目模块 |
|---|---|
| 00.01.01 | 无（仅 Mathlib） |
| 00.01.02 | `R00_01_01_RankIdentity.Main`、`Auxiliary` |
| 01.01.01 | `R00_01_02_CompressionCriterion.RowSpace`、`.Definitions` |
| 00.02.01 | 无（仅 Mathlib） |
| 00.02.02 | `R00_01_02_CompressionCriterion.RowSpace` |
| 00.03.01 | `R00_01_02_CompressionCriterion.RowSpace`、`.Definitions` |
| 00.03.02 | `R00_02_03_RowSpaceForm.Main`、`R00_02_02_Sandwich.Auxiliary`、`R00_01_02_CompressionCriterion.RowSpace` |

下游（仅列 Foundations 的 import）：

- DEC：`R01_01_04.Auxiliary`、`R01_01_07.GramSystem`、`R01_01_07.Claim11_Window` 各 import `CompressionCriterion.RowSpace`；`R01_01_08.Definitions` import `.Definitions` 与 `.Main`；`R01_01_08.SolveCriterion` import `.Algebraic` 与 `.RowSpace`。
- 其余分支目前没有 import Foundations 的模块（MinOrder、FibreGeometry、Kronecker 尚未接入）。

## 6. 应用关系（非证明依赖）

| 成果 | 应用场景 | 证据 |
|---|---|---|
| 00.02.01 | 00.02.02 的夹逼定理用于“可达行对”语境 | 索引 L=3 来自 00.02.01→00.02.02 的**应用**链；Lean 无 00.02.01 引用 |
| 00.02.02 | 00.03.01 的条件用夹逼表述 | 索引把 00.02.02 列为 00.03.01 的前驱，但 00.03.01 的 Lean 未 import Sandwich |
| 00.03.02 | 02.02.03、03.03.01、04.01.01 等 | 文档 5.2；Lean 中无反向引用 |

## 7. 发现的问题

1. **`pairMap` 重复定义且强度不同**：00.01.01 的版本是 `E →ₗ F × G`（一般），00.02.01 的版本是 `E →ₗ F × F`（特例）。
   建议删除 00.02.01 的窄版，改为复用 00.01.01（或公共模块）的版本；这是“一个结论唯一权威定义”的直接违反。
2. **通用行空间 API 放在 00.01.02 内部**：`rowSpace` 等 6 条被 01.01.01、00.02.02–04 与 4 个 DEC 模块使用。
   建议抽出 `lean/Q1/Foundations/Shared/RowSpace.lean`（分支内公共模块，不占成果编号），00.01.02 与其余成果改为 import 它。
   影响面：7 条 import 行（Foundations 4 条 + DEC 3 条）。
3. **索引的“证明依赖”列混入了应用边**：`00.02.02→00.02.01`、`00.03.01→00.02.02` 在 Lean 中没有证明引用；
   应保留在索引的“后续应用”列，而把“证明依赖”改为证明 DAG 的边（或标注边类型）。
4. **`rowSpace_mul_le` 的归属**：它是通用矩阵行空间引理，放在 00.02.02 使 00.03.02 依赖夹逼成果；应随问题 2 一并下沉。
5. **实↔复桥接缺失（真正数学缺口）**：00.01.02 的谱条件是同域版本；00.03.01/04 的 `λ∈ℂ` 对实空间模型需要复化接口
   （`W_ℂ = W ⊗_ℝ ℂ`、`dim_ℝ W = dim_ℂ W_ℂ`、复化与像/核/投影/行空间相容）。当前 Lean 中没有任何 `Complexification` 结果。

## 8. 层级计算

按证明 DAG（不含应用边、把通用行空间 API 视为共享基础）计算：

| 成果 | 证明前驱 | 证明层级 | 索引当前 L | 差异原因 |
|---|---|---|---|---|
| 00.01.01 | — | 0 | 0 | — |
| 00.01.02 | 00.01.01 | 1 | 1 | — |
| 01.01.01 | 共享 API | 0（下沉后）/ 2（下沉前） | 2 | 下沉后只依赖定义与公共引理 |
| 00.02.01 | — | 0 | 2 | 索引 L 由应用链得出，非证明 |
| 00.02.02 | 共享 API | 0（下沉后）/ 2（下沉前） | 3 | 同上：索引含应用边 00.02.01 |
| 00.03.01 | 共享 API | 0（下沉后）/ 2（下沉前） | 4 | 同上：索引含应用边 00.02.02 |
| 00.03.02 | 00.03.01 + 共享 API | 1（下沉后，仅 00.03.01） | 5 | rowSpace_mul_le 下沉后不再依赖 00.02.02 |

**结论：索引的 L 是“应用链深度”，不是“证明依赖深度”。** 两者都有意义，但不能混用；建议在索引中并列 `L_proof` 与 `L_app`。

## 9. 不能消除的技术依赖及原因

- 00.01.02 对 00.01.01 的依赖：证明直接使用秩恒等式，不能消除。
- 00.03.01/00.03.02 对 `pi1/pi2/piLam` 的依赖：这是“条件 6”的定义层，00.03.02 的陈述本身需要这些对象，不能消除。
- 01.01.01/00.02.02/00.03.01 对 `(5a)/(5b)` 定义的依赖：DEC 的定义与压缩条件同源，可下沉到公共 `Conditions.lean`，
  但那会改变 00.01.02 的文档映射（定义属于哪条成果）；建议保留在 00.01.02，仅在图里标注为“定义依赖”。
