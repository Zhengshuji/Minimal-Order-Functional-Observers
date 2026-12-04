# TODO_LEAN：04.02.01 谱下界

## 已验证

`spectral_extension_bounds` 和 `spectral_extension_lower_bound` 已证明空间谱下界，使用 00.03.02 中已验证的 `real_structure_bound`。非零 $W_0$ 和投影包含给出正投影维数。

## 待补

复域版本已闭合：`spectral_extension_lower_bound_complex` 与 `spectral_lower_bound_of_DEC_witness_complex`，用 `local instance` 固定 `F × F` 的乘积模结构，`hle`/`hspec` 由 `DEC` 见证推出；`W₀≠⊥` 由 `fixedRows_pairRowSpace_ne_bot` 给出。剩余：实数据 → 复频率接口（或直接用复域 `DEC`），以及把相对维数下界接到 `qMin`。`relativeDim_rowSpace_fromRows_le` 已给 `dim(W/W₀) ≤ r`，`qMin` 拼接只差行空间/行对空间维数桥。

## 验收

运行本成果的 `lake build`，对最终声明运行 `#check` 和 `#print axioms`。核对原始输入和证明中的每项假设，更新正文 §3.2、`lean/docs/results.json` 和依赖登记。
- **实例钻石（已解决）**：在泛型复谱界的 `section` 内用 `local instance (priority := 10000) : Module ℂ (F × F) := Prod.instModule`，不要用 abbrev；`letI` 放在证明体内无效。
