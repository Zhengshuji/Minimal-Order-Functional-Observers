# 03.01 规模界

## 本节成果

- **03.01.01 系数规模界。** 逐项给出输入派生数据、压缩数据、零自由行数据与固定阶/chart 系统的位长：
  - 固定阶系统：$\beta\le240q\,n^5\mathcal L$；
  - 固定参数系统：$\beta\le56n^3\mathcal L$；
  - 零自由行系统：$O(n^3)$ 个未知量与方程，位操作 $O(n^{21}\mathcal L^2)$。
- 同时给出输入矩阵、核基、行基、零化子与压缩块的中间位长账本，供 03.02 与 03.03 的复杂度证明使用。

## 接口

| Result | Lean 模块 | 主要声明 |
|---|---|---|
| 03.01.01 | `lean/Q1/Section03_ParametricComplexity/Subsection01_SizeBounds/R03_01_01_CoefficientSize/Main.lean` | `bitLenInt_mul_le`、`bitLenInt_sum_mul_le`、`nat_size_le_self`、`BareissBase`、`gramEntry_bitLen_le_of_rows`、`gramEntry_bitLen_le_of_rows_log`、`exists_kernel_basis_bounded`、`compressedPairMatrix_bitLen_le`、`input_compressedPair_annihilator_bound`、`unknown_count_le`、`equation_count_le`、`bit_ops_le` |

- 位长算术、Bareiss 基础、Gram 与部分 Claim 2–6 已形式化。
- Proposition 1 的纸面显式界已给出；端到端“实际 chart 基 → 整系数系统”的 Lean 装配仍待完成，README 不把它标为完整形式化。

- Subsection Tools：暂无
- Lean 入口：`lean/Q1/Section03_ParametricComplexity/Subsection01_SizeBounds/Main.lean`

## 依赖

- **03.01.01**：依赖 02.04.01 的有理基/零化子位长界，以及 02.02.02/02.02.03 的窗口矩阵与 Gram 恒等式。
- **后继**：03.02.01 用固定阶系统 $\beta$ 的界；03.03.01 用固定参数系统 $\beta$ 的界；03.03.02 用零自由行系统的规模与位代价。
- 全局输入为 $A,C,L_0$；全局记号以 `docs/全局定义表.md` 为准。
