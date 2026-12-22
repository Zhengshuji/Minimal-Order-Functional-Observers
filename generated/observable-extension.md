# 可行扩充的 Lean 阅读指南

[数学规格](../blueprint/Observer/ObservableExtension.md) · [公理检查入口](../lean/Q1/Audit/ObservableExtension.lean)

先读核心见证，再沿依赖回查。表格按构建思路排列。链接只证明找到了源码，验收见[试点记录](../management/README.md)。

| 责任 | 源码 |
|---|---|
| 定义 · 固定行包含 | [functionalObservable](../lean/Q1/Section01_ProblemDefinition/Subsection01_OriginalProblem/R01_01_01_SystemModel/Definitions.lean#L128) |
| 定义 · 代数条件 | [rankConditionA](../lean/Q1/Section01_ProblemDefinition/Subsection01_OriginalProblem/R01_01_01_SystemModel/Definitions.lean#L42) |
| 定义 · 全频率条件 | [rankConditionB](../lean/Q1/Section01_ProblemDefinition/Subsection01_OriginalProblem/R01_01_01_SystemModel/Definitions.lean#L49) |
| 支撑 · 夹逼判据取单位阵 | [sandwich_criterion](../lean/Q1/Tools/LinearAlgebra/Subsection02_Subspaces/Sandwich/Main.lean#L30) |
| 支撑 · 复化保持行空间等式 | [rowSpace_complexify_eq_of_rowSpace_eq](../lean/Q1/Section01_ProblemDefinition/Subsection01_OriginalProblem/R01_01_01_SystemModel/Internal/Feasibility.lean#L49) |
| 支撑 · 复化与可观测矩阵可交换 | [complexify_observabilityRows](../lean/Q1/Section01_ProblemDefinition/Subsection01_OriginalProblem/R01_01_01_SystemModel/Internal/Feasibility.lean#L33) |
| 支撑 · 可观测空间不变性 | [observableRowSpace_invariant](../lean/Q1/Section01_ProblemDefinition/Subsection01_OriginalProblem/R01_01_01_SystemModel/Internal/Observability.lean#L122) |
| 支撑 · 矩阵束行空间 | [rowSpace_pencil_sup_eq_observable](../lean/Q1/Section01_ProblemDefinition/Subsection01_OriginalProblem/R01_01_01_SystemModel/Internal/Observability.lean#L143) |
| 支撑 · 复域秩条件 | [rankConditions_of_observable](../lean/Q1/Section01_ProblemDefinition/Subsection01_OriginalProblem/R01_01_01_SystemModel/Internal/Observability.lean#L210) |
| 核心 · 指定行数和空间的见证 | [exists_validRowBlock_of_functionalObservable](../lean/Q1/Observer/Existence/ObservableExtension.lean#L20) |
| 推论 · 自由行数 | [exists_feasibleFree_of_functionalObservable](../lean/Q1/Observer/Existence/ObservableExtension.lean#L75) |
| 推论 · 总行数 | [exists_feasible_of_functionalObservable](../lean/Q1/Observer/Existence/ObservableExtension.lean#L84) |
| 推论 · 满行秩 | [feasible_of_full_row_rank](../lean/Q1/Observer/Existence/ObservableExtension.lean#L98) |

## 数学依赖

~~~mermaid
flowchart TD
    control_invariant["支撑 · 可观测空间不变性"] --> observer_pencil["支撑 · 矩阵束行空间"]
    control_invariant["支撑 · 可观测空间不变性"] --> observer_sufficient["支撑 · 复域秩条件"]
    observer_pencil["支撑 · 矩阵束行空间"] --> observer_sufficient["支撑 · 复域秩条件"]
    control_functional["定义 · 固定行包含"] --> observer_extension["核心 · 指定行数和空间的见证"]
    observer_algebraic["定义 · 代数条件"] --> observer_extension["核心 · 指定行数和空间的见证"]
    observer_spectral["定义 · 全频率条件"] --> observer_extension["核心 · 指定行数和空间的见证"]
    algebra_extension["支撑 · 夹逼判据取单位阵"] --> observer_extension["核心 · 指定行数和空间的见证"]
    algebra_complexRows["支撑 · 复化保持行空间等式"] --> observer_extension["核心 · 指定行数和空间的见证"]
    control_complexRows["支撑 · 复化与可观测矩阵可交换"] --> observer_extension["核心 · 指定行数和空间的见证"]
    observer_sufficient["支撑 · 复域秩条件"] --> observer_extension["核心 · 指定行数和空间的见证"]
    observer_extension["核心 · 指定行数和空间的见证"] --> observer_free["推论 · 自由行数"]
    observer_free["推论 · 自由行数"] --> observer_total["推论 · 总行数"]
    observer_total["推论 · 总行数"] --> observer_full["推论 · 满行秩"]
~~~
