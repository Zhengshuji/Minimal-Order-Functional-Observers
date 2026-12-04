# TODO_LEAN：04.03.02 最小阶观测器的构造

## 已验证

`exists_matrix_lift` 由行空间得到同一行数的原像矩阵，`matrix_lift_with_generalized_inverse` 验证给定 $MGM=M$ 时 $R=ZG$。`exists_matrix_generalized_inverse` 保证 $G$ 可取在输入域内。可取 $M=[N\ AN]$，也覆盖空目标矩阵。

## 待补

选定有理枢轴构造 $G$ 并核算高度。把图卡末行实例化为 $Z$，接入夹逼判据和精确样本。在表示层追踪共享代数参数的分母、次数和输出位长。

## 验收

运行本成果的 `lake build`，对最终声明运行 `#check` 和 `#print axioms`。核对原始输入和证明中的每项假设，更新正文 §3.2、`lean/docs/results.json` 和依赖登记。
