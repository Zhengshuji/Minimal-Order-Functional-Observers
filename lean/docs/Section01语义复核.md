# Section 01 语义复核登记（2026-12-22）

> Section 01 已采用[独立领域模块与分阶段验收规范](../../management/Foundations.md)。下文的目录镜像、试点状态和手工记录仅供历史参考。

> 本表区分四层：独立陈述（`Statements.lean` 中是否有 `_statement`）、证明（`Proofs/` 中是否有对应定理与 `example`）、编译（本轮 `lake build Q1.Section01_ProblemDefinition.Main`）、语义复核（本轮逐条对照成果文档 §3 后的人工结论）。`results.json` 的 Result 级状态不因本表自动改变；这里的“覆盖范围”记录本轮看到的约定与缺口。

| Result | 独立陈述 | 证明 | 编译 | 语义复核（本轮） | 覆盖范围 | 说明 |
|---|---|---|---|---|---|---|
| 01.01.01 | 7/7 | 7/7 | 通过 | 已逐条核对 | 完整（加强版已注明） | 阶与行数定理对任意实矩阵成立；§3.7 的行空间等式由 `exists_validRowBlock_of_functionalObservable` 承担 |
| 01.01.02 | 10/10 | 10/10 | 通过 | 已逐条核对 | 部分：成本模型待确认 | 八类 `Bits≤bits` 已分列；`maxBits_le_sumBits` 只汇总四类；`costAdd` 等是固定尺度，不是可替换参数接口 |
| 01.02.01 | 0（纯定义） | — | 通过 | 定义已核对 | 完整（定义） | 只有 `Definitions.lean` 与 `Main.lean`；无空模块 |
| 01.02.02 | 3/3 | 3/3 | 通过 | 已逐条核对 | 部分：MINFIND 构造规格未编码 | `MINFIND D : Prop` 只表达存在最优解；`OPT_FIND_correct` 只覆盖有限最优值分支，`_top` 覆盖无解分支 |
| 01.02.03 | 7/7 | 7/7 | 通过 | 已逐条核对 | 部分：整数窗口桥接未完成 | Lean 只对自然数窗口 `lo,hi` 陈述；原文整数窗口/负下界到自然数窗口未编码；窗口外全局最优需与上射线/饱和性组合 |
| 01.03.01 | 4/4 | 4/4 | 通过 | 已逐条核对 | 部分：全自由模型只给 0 行可行性 | `fullFree_rankZero` 未单列 `q_min=0`；必要条件声明与正文一致 |
| 01.03.02 | 7/7 | 7/7 | 通过 | 已逐条核对 | 部分：固定维度有理层；统一维度未实现 | 语义层完整；复杂度为 `∀ n p r0, Nonempty (PolyModelReduction ...)`；统一 Sigma 包装见成果文档 §5 的 G1 |
| 01.03.03 | 10/10 | 10/10 | 通过 | 已逐条核对（差异待确认） | 部分：MINFIND_mu 存在性；部分模型条件表述待确认 | `MINFIND_mu` 是存在性命题；`OPT_mu_eq_MINDEC_mu`、`OPT_FIND_mu_correct` 只显式假设 `rank L0=r0`，未显式列出 `io` 的其余秩条件；slot 前端公式的假设宽于正文 |

## 逐条差异与待确认项

| 条目 | 位置 | 当前情况 | 待确认/后续 |
|---|---|---|---|
| 01.01.02.6 | `Definitions.lean` / `Statements.lean` | `costAdd`,`costSub`,`costMul`,`costDiv` 取固定尺度 | 若正文要求可替换成本上界，需要参数化接口或额外的代价关系 |
| 01.02.02.6 / .8 | `Definitions.lean` / `Statements.lean` | `MINFIND` 是存在性 Prop；`FIND_min` 是最优解关系 | 若要证明构造问题或算法，需要另立输出规格（可在后续 Result 中引入，不改变本 Result 的陈述） |
| 01.02.03.5 | `Statements.lean` | 二分规格只对自然数窗口 `lo,hi` | 补整数窗口到自然数窗口的适配，或明确正文按自然数窗口理解 |
| 01.03.01.3 | `Statements.lean` | 只证明 0 行可行 | 补 `q_min=0` 的等式（可由 `qMin` 定义推出） |
| 01.03.02.3–.5 | `Statements.lean` | 语义部分完整；复杂度只对固定 `(n,p,r0)` 的有理层 | 统一维度 Sigma 包装（G1）及量词升级 |
| 01.03.03.4 / .6 | `Definitions.lean` / `Statements.lean` | `MINFIND_mu` 是存在性命题 | 如需要构造问题，另立输出规格 |
| 01.03.03.5 | `Statements.lean` | 部分前端公式假设宽于正文或未显式列出 `io` 条件 | 人工确认是冗余条件还是定义差异；见对应 `_statement` 文档注释 |

以上结论只来自本轮对源码、`Statements` 与成果文档 §3 的对照；`Proofs/` 中具体 tactic 的数学细节仍需按其 `Proofs/` 文件继续复核。
