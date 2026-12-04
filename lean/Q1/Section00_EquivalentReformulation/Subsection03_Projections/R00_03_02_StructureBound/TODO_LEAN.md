# TODO_LEAN：00.03.02 结构界与投影落在 S

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/00_原始问题的等价变形/00.03_投影与结构界/00.03.02_结构界与投影落在 S.md`。

- 当前状态：**partial**
- 已完成：RealComplex.lean 中的 pi1_pairComplex、pi2_pairComplex、finrank_pairComplex、real_structure_bound。
- 已完成：CoordinateChange.lean 中的 firstCoordSubmodule 与其维数公式，以及将行空间送到前 ℓ 个坐标的存在性。
- 已完成：integer_completion_coordinate_change 将给定整数补基、逆矩阵和 Cramer 分子分母界接为同一声明。
- 已完成：clear_completion_denominators、rational_completion_coordinate_change、extend_rows_with_coordinate_vectors。
- 已完成：exists_bounded_coordinate_change 从原矩阵给出行空间标准化与显式分子分母上界，涵盖有序补基。
- 已完成：scanCoordinateRows 的精确查询次数及拒绝时保持张成的证明。
- 已完成：可执行有理 Gram 判定及两批扫描正确性。
- 待补：消元版行列式、求逆与端到端实际位成本。

## 剩余实现

1. 证明可执行消元得到的 Gram 行列式与 Matrix.det 相等。可先接一个仅返回零与非零的证书接口。沿用 coordinateRowsIndependent_spec 和两批扫描定理验证优化后的扫描。
2. 分别证明每次消元的算术操作数、中间整数高度、整除及 gcd 的代价，再用已验证的扫描查询数累计。求逆和写出结果另计，现有 Cramer 界只约束输出高度。
