# 可观测行空间扩充

[正文与量词](../../docs/成果/01_问题定义及问题基本性质/01.01_原问题的描述/01.01.01_系统模型与可行设计.md#observable-extension) · [声明与源码](../../generated/observable-extension.md)

## 验收目标

以正文锚点为规格。对每个实系统，给定 $n\ge1$ 与 $\operatorname{row}L_0\subseteq\mathcal O_C$，见证必须是**同一个**实矩阵 $R$，行数恰为 $\dim\mathcal O_C-\operatorname{rank}L_0$。行空间等式与两条秩条件同时成立。谱条件量词在见证内部，即 $\exists R\,\forall\lambda\in\mathbb C$。不要求 $p,r_0\le n$，也不要求固定行独立。

## 如何检查证明

1. **补行**。夹逼判据取 $M=I$、$W=\mathcal O_C$。下包含来自功能可观测性，上包含来自单位矩阵行空间为全空间。维数单调性排除自然数减法截断。这里用到判据的逆向。
2. **换域**。先把两个实矩阵的行空间等式转到复域，再交换复化与可观测矩阵构造。仅有秩相等无法推出行空间相等。
3. **验证秩**。递增空间稳定给出不变性。对每个频率，矩阵束行空间加上 $CA,C$ 的行空间后恢复整个可观测空间，故两个秩条件成立。
4. **削弱结论**。忘掉行空间等式得到自由行数可行性，再换算为总行数。满行秩时消去 $r_0$。仅有总行数结论无法反推主规格。

## 边界

$r=0$ 时允许空矩阵。固定行相关时仍保留全部原行。这里不验证最优性、可执行算法或位复杂度。下表列出需人工理解的直接证明责任，基础库内部推导由 Lean 检查。各行首列是稳定 ID，依赖用空格分隔，按先决条件在前排列。

| ID | 责任 | Lean 声明 | 依赖 |
|---|---|---|---|
| control.functional | 定义 · 固定行包含 | functionalObservable | |
| observer.algebraic | 定义 · 代数条件 | rankConditionA | |
| observer.spectral | 定义 · 全频率条件 | rankConditionB | |
| algebra.extension | 支撑 · 夹逼判据取单位阵 | sandwich_criterion | |
| algebra.complexRows | 支撑 · 复化保持行空间等式 | rowSpace_complexify_eq_of_rowSpace_eq | |
| control.complexRows | 支撑 · 复化与可观测矩阵可交换 | complexify_observabilityRows | |
| control.invariant | 支撑 · 可观测空间不变性 | observableRowSpace_invariant | |
| observer.pencil | 支撑 · 矩阵束行空间 | rowSpace_pencil_sup_eq_observable | control.invariant |
| observer.sufficient | 支撑 · 复域秩条件 | rankConditions_of_observable | control.invariant observer.pencil |
| observer.extension | 核心 · 指定行数和空间的见证 | exists_validRowBlock_of_functionalObservable | control.functional observer.algebraic observer.spectral algebra.extension algebra.complexRows control.complexRows observer.sufficient |
| observer.free | 推论 · 自由行数 | exists_feasibleFree_of_functionalObservable | observer.extension |
| observer.total | 推论 · 总行数 | exists_feasible_of_functionalObservable | observer.free |
| observer.full | 推论 · 满行秩 | feasible_of_full_row_rank | observer.total |
