# Section04_MinimalOrder 最小阶与构造

Section 04 汇总：最小阶定理、谱下界与紧性，以及最小阶的判定接口与观测器构造。

| Subsection | 主题 | Result |
|---|---|---|
| Subsection01_MinimalOrderTheorem | 最小阶定理 | 04.01.01（单调性、饱和性、最小阶） |
| Subsection02_SpectralBounds | 谱下界与紧性 | 04.02.01、04.02.02 |
| Subsection03_Construction | 判定接口与构造 | 04.03.01、04.03.02 |

- Section Tools：暂无
- Lean 入口：`lean/Q1/Section04_MinimalOrder/Main.lean`

## 主要内容

Section 04 回答"最小阶是多少、如何判定、如何构造"。04.01 给出最小阶定理与饱和现象：可行阶集合 $\Sigma_{FO}(L)$ 是区间，$q_{\min}=\min\Sigma_{FO}(L)$。04.02 给出谱下界（由各 $\lambda$ 处的秩给出）与紧性判据（下界何时可达）。04.03 把最小阶化为可判定的二分接口，并给出最小阶观测器的构造步骤。

## 符号约定（本 Section 内统一）

| 符号 | 含义 | 定义处 |
|---|---|---|
| $q_{\min}$ | 最小阶 $\min\{q:\mathrm{DEC}(q)\}$ | 04.01.01 |
| $\Sigma_{FO}(L)$ | 阶谱（可行阶集合） | 04.01.01 |
| $(5a)(5b)$ | 观测器条件 | 04.01.01 |
| $r(\lambda)$ | 铅笔 $[\lambda L-LA;CA;C]$ 在 $\lambda$ 处的秩 | 04.02.01 |
| 谱下界 | 由 $\sup_\lambda$ 的秩缺口给出的下界 | 04.02.01 |
| 紧性 | 谱下界等于最小阶的条件 | 04.02.02 |
| 二分 | 用 $\mathrm{DEC}(q)$ 的单调性判定 $q_{\min}$ | 04.03.01 |

## Subsection 摘要

- **Subsection01_MinimalOrderTheorem**（最小阶定理）：可行阶集合是区间，最小阶存在且等于最小可行阶；给出饱和（$q\ge q_{\min}$ 均可行的范围）。
- **Subsection02_SpectralBounds**（谱下界与紧性）：由各 $\lambda$ 处的秩缺口给出 $q$ 的下界；紧性判据说明该下界何时可达。
- **Subsection03_Construction**（判定接口与构造）：用 $\mathrm{DEC}(q)$ 的单调性做二分判定 $q_{\min}$，并给出最小阶观测器的构造。

## 与其他 Section 的关系

| 方向 | 关系 |
|---|---|
| 前驱 | Section00（结构界）、Section01（阶数单调性）、Section02（谱条件） |
| 后继 | 无（本 Section 是 Paper I 结论的收口） |
| 被依赖的接口 | 无独立 Lean；接口见各 Result 的 3.2 节 |
