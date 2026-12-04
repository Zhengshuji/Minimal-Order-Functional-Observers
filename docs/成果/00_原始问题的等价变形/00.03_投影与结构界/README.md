# 00.03 投影与结构界

- 00.03.01 条件的行空间形式：`00.03.01_条件的行空间形式.md` —— Claim 1（(5a) 的行空间形式）.
- 00.03.02 结构界与投影落在 S：`00.03.02_结构界与投影落在 S.md` —— Claim 1（上界）与 `Y_S` 代数规格。
- 00.03.03 整数补基与坐标变换位长：`00.03.03_整数补基与坐标变换位长.md` —— 整数补基、清分母、扫描与位长。

## 接口

| Result | 核心接口 | Lean 入口 |
|---|---|---|
| 00.03.01 | `R00_03_01_RowSpaceForm`、`pi1`、`pi2`、`piLam`、`pairRowSpace`、`pi1_pairRowSpace` | `R00_03_01_RowSpaceForm.Main` |
| 00.03.02 | `R00_03_02_StructureBound`、`pi1_eq_pi2_of_spectral`、`finrank_le_two_mul_of_pi1_eq_pi2`、`finrank_add_one_le_of_spectral`、`projections_eq_and_contained_S`、`structure_bound`、`real_structure_bound` | `R00_03_02_StructureBound.Main` |
| 00.03.03 | `R00_03_03_IntegerCompletion`、`integer_completion_coordinate_change`、`exists_ordered_completion`、`scanCoordinateRows_queries` | `R00_03_03_IntegerCompletion.Main` |

- Subsection Tools：暂无
- Lean 入口：`lean/Q1/00_原始问题的等价变形/00.03_投影与结构界/Main.lean`
