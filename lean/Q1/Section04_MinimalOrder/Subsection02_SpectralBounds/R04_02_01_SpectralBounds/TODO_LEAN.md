# TODO_LEAN：04.02.01 谱下界

## 已验证

`spectral_extension_bounds` 和 `spectral_extension_lower_bound` 已证明空间谱下界，使用 00.03.02 中已验证的 `real_structure_bound`。非零 $W_0$ 和投影包含给出正投影维数。

## 待补

在 04.01.01 的实矩阵全复频率接口中取到达最小阶的见证。利用 `pi1_pairRowSpace`、`pi2_pairRowSpace` 和行空间并行叠置公式，把投影和的维数改写成固定两块的秩。用自由行数控制相对维数，再加 $r_0$。

## 验收

运行本成果的 `lake build`，对最终声明运行 `#check` 和 `#print axioms`。核对原始输入和证明中的每项假设，更新正文 §3.2、`lean/docs/results.json` 和依赖登记。
