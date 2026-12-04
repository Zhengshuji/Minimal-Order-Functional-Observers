# TODO_LEAN：04.03.01 判定接口与最小阶二分

## 已验证

`boundedBinarySearch_spec` 处理空区间、无解和首个可行值，`boundedBinarySearch_calls_le_of_cap` 给出显式对数查询界。

## 待补

把 04.03.02 的行提升实例化为结论 39(2)；`DEC` 窗口与 `qMin` 已由 `boundedBinarySearch_qMin` 接好。

## 验收

运行本成果的 `lake build`，对最终声明运行 `#check` 和 `#print axioms`。核对原始输入和证明中的每项假设，更新正文 §3.2、`lean/docs/results.json` 和依赖登记。
