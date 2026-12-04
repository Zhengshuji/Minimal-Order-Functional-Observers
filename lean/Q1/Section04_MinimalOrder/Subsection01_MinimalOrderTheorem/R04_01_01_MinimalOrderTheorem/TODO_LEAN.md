# TODO_LEAN：04.01.01 最小阶定理与饱和

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/04_最小阶与构造/04.01_最小阶定理/04.01.01_最小阶定理与饱和.md`。

- 当前状态：**partial**
- 待补：1 行


## 待补的 Lean 内容

- Claim 6 的上界 `t_min ≤ 2ℓ` ｜ `DEC` 见证的 `W` 与 00.03.02 的 `real_structure_bound` ｜ 未完成

## registry 登记的缺口

- Claim 6 的上界 `t_min ≤ 2ℓ`

## 已知困难与边界（摘自 §4.1/§4.2）

- Claim 1–3 只用到"添加零行不改变行空间/秩"，与 $(5a)(5b)$ 的具体判据无关。
- Claim 4–6 使用 00.02.02 的夹逼与逆向可实现性、00.03.01 的投影结构界；不依赖 00.03.02 的复化桥接。
- 最小阶可达性是有限集上的最小值，未给出构造算法；构造见 04.03.02。

## 验收标准

- `lake build Q1.Section04_MinimalOrder.Subsection01_MinimalOrderTheorem.R04_01_01_MinimalOrderTheorem.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 从已有声明接续

对增加的自由行数归纳使用 DEC_succ。固定最小见证时，抽取 W/W₀ 的基并提升；反向用自由行张成该商空间得到阶数下界。最后限制到 q≤n，并对无解分支及 r=0 单独验证。

## Lean 实施框架

现有入口为 `Q1.Section04_MinimalOrder.Subsection01_MinimalOrderTheorem.R04_01_01_MinimalOrderTheorem.Main`。 可用声明包括 `rowSpace_fromRows_zero`、`rank_fromRows_zero`、`fromRows_zero_mul`、`fromRows_zero_pencil`、`rowSpace_mul_congr`、`rowSpace_pencil_congr`、`rawAlgebraic_iff_rowSpace`、`rawSpectral_iff_finrank`、`rawConditions_congr`、`DEC`、`DEC_succ`。 待证目标见[数学陈述与证明](<../../../../../docs/成果/04_最小阶与构造/04.01_最小阶定理/04.01.01_最小阶定理与饱和.md>)的 §2.4 和 §3.1。

### 接口与表示

用现有 `DEC_of_le`、`exists_DEC_le_iff` 实例化同域阈值接口。新增 `FeasibleSpace` 与 `dec_iff_exists_feasibleSpace`，把 `W₀ ≤ W ≤ T`、维数界、谱判据放到明确的四个字段。

### 声明草图

下列是目标类型的草图。大写辅助谓词、数据类型和未绑定记号按上面的表示补齐，已有声明沿用现有签名。

```text
dec_iff_exists_feasibleSpace : DECOriginal input (r₀+r) ↔
  ∃ W : Submodule ℝ E, W₀ ≤ W ∧ W ≤ T ∧ FeasibleSpace W ∧
    Module.finrank ℝ W ≤ Module.finrank ℝ W₀ + r
```

### 证明顺序

由夹逼得到任意矩阵见证的空间和自由行数界；反向用 `sandwich_converse` 抬升空间，再经 `raw_conditions_via_W` 回到 DEC。取可行扩张维数最小值，配合 `structure_bound` 得 `2ℓ` 及原始 `q≤n` 截断。实设计用复谱桥接。

### 验收

无解需显式用 `Option ℕ` 或 `WithTop ℕ`，不能直接使用 `Nat.find` 而无存在证明。将 `Q` 低于或超过允许范围的情形分别验证。

## 分步实现与验证

1. **先拆出可独立验证的引理**

   先给原始阶数谓词加守卫 `r₀ ≤ q ∧ q ≤ n`，内部用 `DEC ... (q-r₀)`。证明在守卫下 `r₀+(q-r₀)=q`，用 `omega` 解决自然数算术。

2. **衔接到本成果的核心证明**

   从矩阵到空间用 `sandwich`，从空间到矩阵用 `sandwich_converse`。将同一 W 上的投影条件通过 `raw_conditions_via_W` 改写为原始秩条件，实数据版本调用所在域正确的桥。这样阈值、最优阶可以只在空间规格上证明。

3. **收束到可验收的声明**

   有限集合证明用 `Finset.filter` 保存允许自由行数；若谓词不可判定仅在规格端 `classical`。有解时由 `Finset.min'` 的成员性与最小性给 `some`，无解给 `none`，并用有界 `DEC_of_le` 证明饱和。

4. **逐层检查**

   在 `lean/` 下先运行 `lake env lean <新增证明文件的相对路径>`，确认当前子引理单独通过；把新增模块导入成果入口后运行 `lake build Q1.Section04_MinimalOrder.Subsection01_MinimalOrderTheorem.R04_01_01_MinimalOrderTheorem.Main`。 对最终声明用 `#check @声明名` 检查所有假设和量词，用 `#print axioms 声明名` 检查证明依赖。
- **矩阵桥接卡点**：把 `DEC_pairRowSpace_conditions` 重述到 `rowSpace (L * rowPairMatrix N A)` 时，目标里是 `↑splitEquiv`，桥接定理里是 `splitEquiv.toLinearMap`，`rw` 不匹配；已把桥接定理陈述改成强制转换形式；从 `Main` 复用该等式时仍因隐式 `splitEquiv` 参数与目标中的 `↑splitEquiv` 不匹配而失败，下一步在证明中先 `change` 到桥接等式的精确形式。
- **Claim 4 的索引障碍（已解决）**：`sandwich_converse` 与 `exists_rows_realizing_W` 已推广到任意 `Fintype` 列索引，故 `M = rowPairMatrix N A` 可直接代入。已新增 `rowSpace_mul_rowPairMatrix_map'`（RHS 用 `(L*A)*N`）；剩余是 `hpairW` 与目标中 `fromRows` 展开形式（`(L0*M).fromRows (R*M)` vs `L0.fromRows R * M`）的对齐。
- **Claim 4 最后一步的 fromRows 对齐**：`hpairW` 简化后是 `(L0*M).fromRows (R*M)`，目标是 `L0.fromRows Rm * M`；`Matrix.fromRows_mul` 在 `piLam` 的 `finrank` 下未能完成替换。下一步把 `L`/`Wm` 直接用 `fromRows` 展开形式陈述，避免 simp 后再匹配。
