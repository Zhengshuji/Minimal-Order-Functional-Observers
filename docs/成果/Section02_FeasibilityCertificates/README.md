# Section02_FeasibilityCertificates 可行性判定与证书

Section 02 汇总：线性约束消元与秩一致性、谱条件的有限形式、证书与精确判定，以及有理数据与位长。

| Subsection | 主题 | Result |
|---|---|---|
| Subsection01_RankConsistency | 线性约束消元与秩一致性 | 02.01.01 |
| Subsection02_SpectralForms | 谱条件的有限形式 | 02.02.01、02.02.02、02.02.03 |
| Subsection03_Certificates | 证书与精确判定 | 02.03.01、02.03.02、02.03.03 |
| Subsection04_RationalData | 有理数据与位长 | 02.04.01、02.04.02 |

- Section Tools：暂无
- Lean 入口：`lean/Q1/Section02_FeasibilityCertificates/Main.lean`

## 主要内容

Section 02 把"存在观测器"的判定拆成四层。第一层把线性系统 $Mb=c$ 的相容性化为秩等式与初等对称函数形式（02.01）。第二层把谱条件 $(5b)$ 化为有限对象：Bézout 次数界、次数窗口矩阵，以及 Gram 核的 Cauchy–Binet 形式（02.02）。第三层给出零自由行情形的五条等价、Gram 证书与精确有理判定（02.03）。第四层给出有理基、零化子与 chart 数据的位长界（02.04）。

## 符号约定（本 Section 内统一）

| 符号 | 含义 | 定义处 |
|---|---|---|
| $M$，$c$，$b$ | 线性系统 $Mb=c$ 的数据与未知量 | 02.01.01 |
| $\Gamma=MM^{\mathsf T}$，$\Gamma'=MM^{\mathsf T}+cc^{\mathsf T}$ | Gram 矩阵 | 02.01.01 |
| $e_j$ | 第 $j$ 个初等对称函数（半正定矩阵上判秩） | 02.01.01 |
| $\omega$ | 压缩维数 $\operatorname{rank}H$ | 02.02.02 |
| $W_\omega$ | 次数窗口矩阵 | 02.02.02 |
| 极大子式与 $\gcd$ | 谱条件 $(5b)$ 的有限判据 | 02.02.03 |
| $\operatorname{bitLen}$ | 有理系数/矩阵的位长 | 02.04.01 |
| 有理基与零化子 | 有理数域上的基与消去多项式 | 02.04.01 |

## Subsection 摘要

- **Subsection01_RankConsistency**（线性约束消元与秩一致性）：结论 9 给出 $\exists b:\ Mb=c\iff\operatorname{rank}(MM^{\mathsf T})=\operatorname{rank}(MM^{\mathsf T}+cc^{\mathsf T})$；结论 10 用初等对称函数给出同一判据的多项式形式。
- **Subsection02_SpectralForms**（谱条件的有限形式）：结论 11 给出 Bézout 次数界，结论 12 给出次数窗口矩阵 $W_\omega$，结论 15 把 Gram 核写成 Cauchy–Binet 形式，结论 17 说明它与约化铅笔一致。
- **Subsection03_Certificates**（证书与精确判定）：结论 24 给出零自由行情形的五条等价；结论 13/14 给出 Gram 证书；结论 25（Proposition 4）给出精确有理判定。
- **Subsection04_RationalData**（有理数据与位长）：结论 18 给出有理基与零化子的位长界，结论 19 给出有理 chart 数据。

## 与其他 Section 的关系

| 方向 | 关系 |
|---|---|
| 前驱 | Section00（压缩判据与结构界） |
| 后继 | Section03（规模与复杂度估计使用本 Section 的位长界与窗口矩阵） |
| 被依赖的接口 | `rank_consistency`、`windowMatrix`、`gram_certificate`、`exists_rational_bases_bounded` |
