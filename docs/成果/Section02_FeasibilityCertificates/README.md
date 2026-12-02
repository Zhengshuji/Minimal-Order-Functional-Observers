# Section02 可行性判定与证书

Section 02 汇总：可行性判定、谱条件的有限形式、证书与精确判定，以及有理数据与位长。

| Subsection | 主题 | Result |
|---|---|---|
| Subsection01_RankConsistency | 线性约束消元与秩一致性 | 02.01.01 |
| Subsection02_SpectralForms | 谱条件的有限形式 | 02.02.01、02.02.02、02.02.03 |
| Subsection03_Certificates | 证书与精确判定 | 02.03.01、02.03.02、02.03.03 |
| Subsection04_RationalData | 有理数据与位长 | 02.04.01、02.04.02 |

- Section Tools：暂无
- Lean 入口：`Q1.Section02_FeasibilityCertificates.Main`

## 符号约定（本 Section 内统一）

| 符号 | 含义 | 定义处 |
|---|---|---|
| $M$，$c$，$b$ | 线性系统 $Mb=c$ 的数据与未知量 | 02.01.01 |
| $\Gamma=MM^{\mathsf T}$，$\Gamma'=MM^{\mathsf T}+cc^{\mathsf T}$ | Gram 矩阵 | 02.01.01 |
| $e_j$ | 初等对称函数（半正定矩阵上判秩） | 02.01.01 |
| $\gcd$ 极大子式 | 谱条件 $(5b)$ 的有限判据 | 02.02.03 |
| $\operatorname{bitLen}$ | 有理系数位长 | 02.04.01 |

## Subsection 摘要

- **Subsection01_RankConsistency**（线性约束消元与秩一致性）：结论 9（秩一致判据）。
- **Subsection02_SpectralForms**（谱条件的有限形式）：结论 11（Bézout 次数界）。（共 3 篇）
- **Subsection03_Certificates**（证书与精确判定）：结论 24（零自由行铅笔的五条等价）。（共 3 篇）
- **Subsection04_RationalData**（有理数据与位长）：结论 18（有理基与零化子）。（共 2 篇）

## 与其他 Section 的关系

| 方向 | 关系 |
|---|---|
| 前驱 | 00 |
| 后继 | 03 |
| 被依赖的接口 | `maximalMinor`、`eval_maximalMinor`、`selectedCols`、`BitLenAdd`、`bitLenMat_le_inputLen`、`mat_den_size_le_sum` |
