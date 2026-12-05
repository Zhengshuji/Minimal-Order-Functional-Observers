# 06.03 行槽模型与复杂度

- 06.03.01 行槽模型的最小阶：`06.03.01_行槽模型的最小阶.md` —— 行槽模型的最小阶。
- 06.03.02 三种阶数约定：`06.03.02_三种阶数约定.md` —— 三种阶数约定。
- 06.03.03 位复杂度账本：`06.03.03_位复杂度账本.md` —— 位账本。
- 06.03.04 主定理与复杂度状态：`06.03.04_主定理与复杂度状态.md` —— 主定理，按阶数约定分述。

## 接口

| Result | 核心接口 | Lean 入口 |
|---|---|---|
| 06.03.01 | `union_sup`、`finrank_comap_subtype_of_le`、`finrank_map_mkQ_add`、`finrank_le_map_add_ker`、`finrank_map_le`、`finrank_comap_eq` | `R06_03_01_RowSlotOrder.Main` |
| 06.03.02 | 部分（矩阵层接口） | `R06_03_02_RowSlotComplexity` |
| 06.03.03 | 部分（抽象预算） | `R06_03_03_RowSlotComplexity` |
| 06.03.04 | 部分（截断引理） | `R06_03_04_RowSlotComplexity` |

- Subsection Tools：暂无
- Lean 入口：`lean/Q1/Section06_Kronecker/Subsection03_RowSlotComplexity/`
