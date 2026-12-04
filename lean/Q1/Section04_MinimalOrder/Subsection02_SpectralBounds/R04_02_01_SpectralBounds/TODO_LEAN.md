# TODO_LEAN：04.02.01 谱下界

## 已验证

`spectral_extension_bounds` 和 `spectral_extension_lower_bound` 已证明空间谱下界，使用 00.03.02 中已验证的 `real_structure_bound`。非零 $W_0$ 和投影包含给出正投影维数。

## 待补

已把空间下界搬到矩阵形式，并由 `spectral_lower_bound_of_DEC_witness` 从 `DEC` 见证推出 `hle`；`W₀≠⊥` 由 `fixedRows_pairRowSpace_ne_bot` 在 `L₀N≠0` 时给出。剩余：`pairComplex` 的复谱 `hspec`，再把相对维数下界接到 `qMin`。

## 验收

运行本成果的 `lake build`，对最终声明运行 `#check` 和 `#print axioms`。核对原始输入和证明中的每项假设，更新正文 §3.2、`lean/docs/results.json` 和依赖登记。
- **复域接口的实例钻石**：直接对 `Submodule ℂ (F × F)` 陈述复谱界会撞上 `Prod.instModule` 与 `Complexification.instModuleComplexProd`；需用 `ComplexRowPair` 的高优先级实例，或仅在 `F = Fin k → ℂ` 上陈述。
