# Section00 原始问题的等价变形

## 模块

- `Subsection01_Compression/r00_01_02_compression.py`：`compress`，构造
  `N`、`H = L0 N`、`H_A = L0 A N` 与行对 `M = [N | A N]`。

## 工具

以下基础工具放在 `shared/`（被多个 Section 共用，不属于单个 Result）：

- `shared/sympy_linear_algebra.py`：`rank`、`row_basis`、`columns`、`matrix_from_data`；
- `shared/exact_linear_algebra.py`：Fraction 版精确线性代数。

00.02.02（夹逼与可实现性）与 00.03（投影与结构界）目前没有独立算法模块，由 06 的
DP 与见证恢复直接使用。
