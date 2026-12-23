# 01.01.01 §3.7 · 可观测扩充

[完整阅读页](foundations.md) · [依赖](foundations.graph.md) · [审计](../lean/Q1/Audit/Foundations.lean)

## [指定空间的同一见证](foundations.md#observer.extension)

[Q1.Observer.Model.exists_validRowBlock_of_functionalObservable](../lean/Q1/Observer/Model/Proofs/Observability.lean#L12)

若 $n\ge1$ 且 $\operatorname{row}L_0\subseteq\mathcal O_C$，存在同一实自由块 $R$，恰有 $n_0-\operatorname{rank}L_0$ 行，使 $[L_0;R]$ 张成 $\mathcal O_C$ 且同时满足两条秩条件。

在实域补齐缺少的基方向。复化后的空间 $V$ 对右乘 $A$ 封闭，故代数条件成立。对每个频率令 $N=V(\lambda I-A)+\operatorname{row}[CA;C]\subseteq V$。由 $uA=\lambda u-u(\lambda I-A)$ 知 $NA\subseteq N$。因 $N$ 包含输出行，得 $V\subseteq N$，故谱条件也成立。

## [自由行数](foundations.md#observer.free)

[Q1.Observer.Model.exists_feasibleFree_of_functionalObservable](../lean/Q1/Observer/Model/Proofs/Observability.lean#L29)

若 $n\ge1$ 且功能可观测，则 $n_0-\operatorname{rank}L_0$ 个自由行可行。

取可观测空间扩充见证，保留两条秩等式。

## [满行秩特例](foundations.md#observer.full)

[Q1.Foundations.fullRankExtension](../lean/Q1/Foundations/Bridges.lean#L50)

若 $n\ge1$、功能可观测且固定块满行秩，则 $n_0$ 行可行。

代入 $\operatorname{rank}L_0=r_0$ 并化简总行数。

## [总行数](foundations.md#observer.total)

[Q1.Observer.Model.exists_feasible_of_functionalObservable](../lean/Q1/Observer/Model/Proofs/Observability.lean#L43)

若 $n\ge1$ 且功能可观测，则总行数 $r_0+n_0-\operatorname{rank}L_0$ 可行。

由子空间包含知固定块秩不超过 $n_0$，消去自然数截断后使用自由行见证。
