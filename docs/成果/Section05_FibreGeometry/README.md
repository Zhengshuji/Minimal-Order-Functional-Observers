# Section05_FibreGeometry 纤维几何与固定行模型

Section 05 汇总：纤维的仿射结构、坏集的闭性，以及固定行模型与反例。

| Subsection | 主题 | Result |
|---|---|---|
| Subsection01_FibreStructure | 纤维结构与谱判据 | 05.01.01、05.01.02、05.01.03 |
| Subsection02_BadSets | 坏集与分层几何 | 05.02.01、05.02.02 |
| Subsection03_FixedRows | 规定行模型与反例 | 05.03.01、05.03.02、05.03.03 |

- Section Tools：暂无
- Lean 入口：`lean/Q1/Section05_FibreGeometry/Main.lean`

## 主要内容

Section 05 研究固定固定行 $L_0$ 后可行 $L$ 的几何。05.01 给出纤维 $\mathcal F_U$ 的仿射结构（陪集、非空判据、乘积纤维），以及纤维上的判据与特化引理、内蕴形式与单边随机检验。05.02 研究坏集 $\mathrm{Bad}$：每点坏、一致坏系数判据、固定谱因子、层上闭性与闭性定理，以及列消失/列相关/自动相容区域等不可行充分条件。05.03 处理固定行模型：固定行纤维、固定行谱因子，以及例 23–27 的反例（$\tau=1$ 纤维、坏点非内点、薄层可行、坏集不闭）。

## 符号约定（本 Section 内统一）

| 符号 | 含义 | 定义处 |
|---|---|---|
| $\mathcal F_U$ | 固定行 $L_0$ 的可行 $L$ 纤维 | 05.01.01 |
| $U$ | 固定行数据（$L_0$ 及其像） | 05.01.01 |
| $\mathrm{Bad}$ | 坏集（存在坏点/坏纤维的集合） | 05.02.04 |
| $\deg g$ | 坏点多项式的次数 | 05.02.01 |
| $\mathrm{Gr}(r,n)$ | 行空间参数空间 | 05.02.06 |
| $\gcd$ | 谱条件的有限判据 | 05.03.02 |
| $\tau$ | 覆盖/度参数 | 05.03.03 |

## Subsection 摘要

- **Subsection01_FibreStructure**（纤维的仿射结构）：纤维是非空仿射集（陪集）；判据只依赖 $U$ 与可达集；内蕴形式与单边随机检验给出可计算版本。
- **Subsection02_BadSets**（坏集与闭性）：坏集可由系数判据刻画，并在层上闭；列消失/列相关给出不可行充分条件；自动相容区域刻画 $\tau=1$ 枚举。
- **Subsection03_FixedRows**（固定行与反例）：固定行纤维与谱因子；例 23–27 说明 $\tau=1$ 可行、坏点非内点、薄层可行、坏集在 Grassmannian 上不闭。

## 与其他 Section 的关系

| 方向 | 关系 |
|---|---|
| 前驱 | Section00（$W$、$H$ 的记号与结构界）、Section02（谱条件） |
| 后继 | 无（Paper V 侧结论） |
| 被依赖的接口 | `fibre_nonempty_iff`、`fibre_eq_coset`、`gramKernelEval` |
