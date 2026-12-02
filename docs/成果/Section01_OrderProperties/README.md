# Section01_OrderProperties 阶数判定的基本性质

Section 01 汇总：判定条件 $\mathrm{DEC}(q)$ 关于阶数 $q$ 的单调性，是后续阶数比较、最小阶二分与谱下界的基础。

| Subsection | 主题 | Result |
|---|---|---|
| Subsection01_Monotonicity | 阶数单调性 | 01.01.01 |

- Section Tools：暂无
- Lean 入口：`lean/Q1/Section01_OrderProperties/Main.lean`

## 主要内容

Section 01 只含一篇原子成果：阶数单调性。核心断言是 $\mathrm{DEC}(q)\Rightarrow\mathrm{DEC}(q+1)$，从而对一切 $q'\ge q$ 有 $\mathrm{DEC}(q')$。证明采用补零构造：在已有自由行块 $R$ 之后追加一行零，逐块验证 $(5a)(5b)$ 的秩条件不变；文中给出 $\mathrm{fromRows}$ 的零行恒等式，使论证对任意固定行数 $r_0$ 成立。

## 符号约定（本 Section 内统一）

| 符号 | 含义 | 定义处 |
|---|---|---|
| $q$ | 观测器阶数（行数） | 01.01.01 |
| $r_0$ | 固定行数，$0\le r_0\le q$ | 01.01.01 |
| $R$ | 自由行块，$R\in\mathbb R^{(q-r_0)\times n}$ | 01.01.01 |
| $L=[L_0;R]$ | 观测器行块，$q$ 行 | 01.01.01 |
| $\mathrm{DEC}(q)$ | 存在 $R$ 使 $L$ 满足 $(5a)(5b)$ | 01.01.01 |
| $\operatorname{rank}[\cdot]$ | 行空间维数 | 01.01.01 |

## Subsection 摘要

- **Subsection01_Monotonicity**（阶数单调性）：$\mathrm{DEC}(q)$ 关于 $q$ 单调不减；用补零构造把 $q$ 阶可行解提升为 $q+1$ 阶可行解，并给出 $\mathrm{fromRows}$ 的零行恒等式。

## 与其他 Section 的关系

| 方向 | 关系 |
|---|---|
| 前驱 | 无（只用到 $\mathrm{DEC}(q)$ 的定义） |
| 后继 | Section03（固定阶判定的阶数比较）、Section04（最小阶二分） |
| 被依赖的接口 | `DEC_succ`、`fromRows_zero_mul`、`fromRows_zero_pencil`、`rank_fromRows_zero` |
