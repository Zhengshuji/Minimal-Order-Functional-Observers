# TODO_LEAN：00.03.02 结构界与投影落在 S

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/00_原始问题的等价变形/00.03_投影与结构界/00.03.02_结构界与投影落在 S.md`。

- 当前状态：**partial**
- 已形式化：4 行；待补：2 行

## 已形式化

- Claim 1（上界：$\pi_1=\pi_2$、$\dim W\le2\omega$） ｜ `Auxiliary.lean` / `pi1_eq_pi2_of_spectral`；`Bound.lean` / `finrank_le_two_mul_of_pi1_eq_pi2` ｜ 已形式化
- Claim 2（下界：$\omega+1\le\dim W$） ｜ `Bound.lean` / `finrank_add_one_le_of_spectral` ｜ 已形式化
- Claim 3（投影落在 $S$） ｜ `Projection.lean` / `projections_eq_and_contained_S` ｜ 已形式化
- Main Theorem（结构界） ｜ `Main.lean` / `structure_bound` ｜ 已形式化
- 复化重排子空间 ｜ `...RealComplex` / `pairComplex`、`mem_pairComplex`、`pi1/pi2_pairComplex`、`pairComplexEquiv`、`finrank_pairComplex` ｜ 完整
- 实数据/复谱结构界 ｜ `...RealComplex` / `real_structure_bound` ｜ 完整
- 坐标变换到 `S`（代数核心） ｜ `...CoordinateChange` / `rowSpace_mul_eq_map`、`finrank_rowSpace_mul_isUnit` ｜ 部分（换基协变；`Y_S` 构造/位长未接）
- `Y_S` 的矩阵接口 ｜ `...CoordinateChange` / `matrixOfLinearEquiv`、`rowSpace_mul_matrixOfLinearEquiv`、`isUnit_det_matrixOfLinearEquiv`、`isUnit_matrixOfLinearEquiv`、`rowMulEquiv_matrixOfLinearEquiv` ｜ 部分（换基等价→可逆矩阵及其 rowMulEquiv 已完成）
- `Y_S` 的存在性 ｜ `...CoordinateChange` / `exists_linearEquiv_map_le_of_finrank_eq`、`exists_linearEquiv_map_eq_of_finrank_eq`、`firstCoordSubmodule`、`exists_matrix_rowSpace_eq_firstCoord` ｜ 完整（行空间版本）
- 复化重排子空间（成员层） ｜ `...RealComplex` / `pairComplex`、`mem_pairComplex`、`pi1_pairComplex`、`pi2_pairComplex` ｜ 部分（投影相容；维数未接）
- 复化维数（工具层） ｜ `Q1.Tools.Complexification` / `finrank_complexification`、`finrank_complexifySubmodule` ｜ 完整（工具）

## 待补的 Lean 内容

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

- **表示路线**（与 ChatGPT 讨论后）：保留 `E×E` 复化模型，用 `complexifyProdEquiv : (E×F)ℂ ≃ Eℂ × Fℂ` 重排坐标，把 `W` 的复化送到 `Fℂ × Fℂ`，使 `π₁/π₂` 成为复线性投影；外层 diamond 已用显式 `@LinearMap`/`@Submodule ... Prod.instModule` 解决（`complexifyProdLinear`、`complexifyPairSubmodule`）；剩余是下游 `mem/π₁/π₂` 的实例对齐与 `real_structure_bound`。

- **π₁/π₂ 对齐细节**：证 `pi1_pairComplex` 时，`complexifySubmodule (pi1 W)` 的元素类型被 Lean 推成 `F×F`（应为 `F`）；需在 `pi1` 上显式给出 `(F := F) (G := F)` 或先 `change` 固定类型，再写成员证明。

## 从已有声明接续

先在实投影上使用 structure_bound，再利用复化的投影相容性逐个 λ 搬运秩。坐标压缩需为 S 选有理枢轴基并记录逆子阵分母；维数相等本身不能提供位长界。

## Lean 实施框架

现有入口为 `Q1.Section00_EquivalentReformulation.Subsection03_Projections.R00_03_02_StructureBound.Main`。 可用声明包括 `structure_bound`、`projections_eq_and_contained_S`。 待证目标见[数学陈述与证明](<../../../../../docs/成果/00_原始问题的等价变形/00.03_投影与结构界/00.03.02_结构界与投影落在 S.md>)的 §2.4 和 §3.1。

### 接口与表示

`RealData.lean` 复用 `structure_bound` 和 `finrank_complexifySubmodule`。先暴露针对实子空间的 `real_structure_bound`，再把有理坐标与位长放到 `Coordinates.lean`。

### 声明草图

下列是目标类型的草图。大写辅助谓词、数据类型和未绑定记号按上面的表示补齐，已有声明沿用现有签名。

```text
real_structure_bound (hW : W ≠ ⊥) (hAlg : pi2 W ≤ pi1 W)
    (hSpec : ∀ z : ℂ, finrankOfComplexProjection z W = ω) :
  ω + 1 ≤ Module.finrank ℝ W ∧ Module.finrank ℝ W ≤ 2 * ω
```

### 证明顺序

复化后套结构界，借投影相容性搬回实维数。选 `S` 的有理行基 `B`，用非零枢轴子阵定义坐标右逆，在同一有理枢轴上复用有理零化子位长界。分别给出坐标求值正确性、自由变量数不变与分子分母长度。

### 验收

`W = ⊥` 和 `S = ⊥` 时用零维坐标，正下界明写 `W ≠ ⊥`。实维数桥和有理位长界可分别构建。

## 分步实现与验证

1. **先拆出可独立验证的引理**

   把 `W ≠ ⊥` 变成 `∃ w ∈ W, w ≠ 0`，见证 `(w,0)` 证明复化非零；用 `00.03.01` 的像交换把实投影包含转成复投影包含。对复空间调用 `structure_bound`，对返回的每个 `finrank ℂ` 明确用 `finrank_complexifySubmodule` 化到实域。

2. **衔接到本成果的核心证明**

   选 `S` 的基行矩阵 B 及枢轴集 J。编码为取 J 坐标后右乘 `(B.submatrix id J)⁻¹`，解码为右乘 B。先对 `x=cB` 证明解码编码为 x，再由枢轴可逆证明编码解码为 c，最后可用 `LinearEquiv.ofLinearMap` 打包。

3. **收束到可验收的声明**

   位长版在 `ℚ` 中独立做。用 Cramer 法则的分子子式与公共分母，单独记录 `det ≠ 0`。有理数据定理与复频率定理只在坐标交换等式处相接。

4. **逐层检查**

   在 `lean/` 下先运行 `lake env lean <新增证明文件的相对路径>`，确认当前子引理单独通过；把新增模块导入成果入口后运行 `lake build Q1.Section00_EquivalentReformulation.Subsection03_Projections.R00_03_02_StructureBound.Main`。 对最终声明用 `#check @声明名` 检查所有假设和量词，用 `#print axioms 声明名` 检查证明依赖。
- **`firstCoordSubmodule` 卡点**：用 `Submodule.span` 定义前 `ℓ` 个标准基向量后，`finrank` 的类型类实例仍指向旧子类型，`change`/`rw` 触发 `isDefEq` 心跳超时；下一步改用 `LinearMap.ker` 的尾坐标投影 + 秩-零化度，或显式构造 `firstCoordSubmodule ≃ₗ (Fin ℓ → K)`。
