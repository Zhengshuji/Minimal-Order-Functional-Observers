# TODO_LEAN：00.03.02 结构界与投影落在 S

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/00_原始问题的等价变形/00.03_投影与结构界/00.03.02_结构界与投影落在 S.md`。

- 当前状态：**partial**
- 已形式化：4 行；待补：2 行

## 已形式化

- Claim 1（上界：$\pi_1=\pi_2$、$\dim W\le2\omega$） ｜ `Auxiliary.lean` / `pi1_eq_pi2_of_spectral`；`Bound.lean` / `finrank_le_two_mul_of_pi1_eq_pi2` ｜ 已形式化
- Claim 2（下界：$\omega+1\le\dim W$） ｜ `Bound.lean` / `finrank_add_one_le_of_spectral` ｜ 已形式化
- Claim 3（投影落在 $S$） ｜ `Projection.lean` / `projections_eq_and_contained_S` ｜ 已形式化
- Main Theorem（结构界） ｜ `Main.lean` / `structure_bound` ｜ 已形式化

## 待补的 Lean 内容

- 实数据/复谱的复化桥接（dim_ℂ Wℂ = dim_ℝ W 与投影相容） ｜ — ｜ 未形式化（registry 登记）
- 坐标变换到 S 的 Y_S 与位长估计（算法层，未形式化） ｜ — ｜ 未形式化（registry 登记）

## registry 登记的缺口

- 实数据/复谱的复化桥接（dim_ℂ Wℂ = dim_ℝ W 与投影相容）
- 坐标变换到 S 的 Y_S 与位长估计（算法层，未形式化）

## 已知困难与边界（摘自 §4.1/§4.2）

- **实数据与复谱。** 数据是实矩阵，但 (5b) 的 $\lambda$ 取遍 $\mathbb C$；Claim 2 的下界必须把 $F$ 复化后取特征值。若只在 $\mathbb R$ 上量化 $\lambda$，特征值可能不存在，下界论证不成立。
- **附注不在本条范围。** 附注（坐标变换到 $S$ 的 $Y_S$ 与位长估计）属算法层论证，不是本条的数学命题；本条的 Lean 覆盖（3.2）只对应其数学 Claims。
- **不涉及的范围。** 本条只给 $\dim W$ 的界与投影包含；不涉及最小阶、观测器构造或判定复杂度。

## 验收标准

- `lake build Q1.Section00_EquivalentReformulation.Subsection03_Projections.R00_03_02_StructureBound.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 从已有声明接续

先在实投影上使用 structure_bound，再利用复化的投影相容性逐个 λ 搬运秩。坐标压缩需为 S 选有理枢轴基并记录逆子阵分母；维数相等本身不能提供位长界。
