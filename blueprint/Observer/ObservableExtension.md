# 可观测行空间扩充

[正文与量词](../../docs/成果/01_问题定义及问题基本性质/01.01_原问题的描述/01.01.01_系统模型与可行设计.md#observable-extension) · [声明与源码](../../generated/observable-extension.md)

## 验收目标

以正文锚点为规格。对每个实系统，给定 $n\ge1$ 与 $\operatorname{row}L_0\subseteq\mathcal O_C$，见证必须是**同一个**实矩阵 $R$，行数恰为 $\dim\mathcal O_C-\operatorname{rank}L_0$。行空间等式与两条秩条件同时成立。谱条件量词在见证内部，即 $\exists R\,\forall\lambda\in\mathbb C$。不要求 $p,r_0\le n$，也不要求固定行独立。

## 如何检查证明

1. **补行**。把可观测矩阵堆在固定块下方。功能可观测性保证堆叠后的行空间恰为可观测空间。在模去固定行空间的商空间中选基，按互异下标取原行。
2. **换域**。先把两个实矩阵的行空间等式转到复域，再交换复化与可观测矩阵构造。仅有秩相等无法推出行空间相等。
3. **验证秩**。递增空间稳定给出不变性。对每个频率，矩阵束行空间加上 $CA,C$ 的行空间后恢复整个可观测空间，故两个秩条件成立。
4. **削弱结论**。忘掉行空间等式得到自由行数可行性，再换算为总行数。满行秩时消去 $r_0$。仅有总行数结论无法反推主规格。

## 边界

$r=0$ 时允许空矩阵。固定行相关时仍保留全部原行。这里不验证最优性、可执行算法或位复杂度。

## 支撑引理

- [选行](../../lean/Q1/LinearAlgebra/RowSpace/Selection.lean)的 select_rows 在任意域上给出互异下标。
- [实复桥接](../../lean/Q1/Observer/Model/Internal/Feasibility.lean)中，rowSpace_complexify_eq_of_rowSpace_eq 传递行空间等式，complexify_observabilityRows 交换复化与可观测矩阵构造。
- [频率条件](../../lean/Q1/Observer/Model/Internal/Observability.lean)中，rowSpace_pencil_sup_eq_observable 逐频率证明行空间相等，rankConditions_of_observable 合并两条秩条件。
- [存在性证明](../../lean/Q1/Observer/Existence/ObservableExtension.lean)按见证、自由行数、总行数、满秩特例逐步推导。公开结论分别引用内部证明，LeanArchitect 因而可能给它们列出相同的前置节点。上述推导顺序用于阅读，实际依赖见[依赖页](../../generated/foundations.graph.md)。
