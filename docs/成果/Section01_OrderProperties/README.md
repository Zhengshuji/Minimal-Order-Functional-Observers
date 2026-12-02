# Section01 阶数判定的基本性质

Section 01 汇总：阶数 q 变化时判定条件的单调性，是后续所有阶数比较的基础。

| Subsection | 主题 | Result |
|---|---|---|
| Subsection01_Monotonicity | 阶数单调性 | 01.01.01 |

- Section Tools：暂无
- Lean 入口：`Q1.Section01_OrderProperties.Main`

## 符号约定（本 Section 内统一）

| 符号 | 含义 | 定义处 |
|---|---|---|
| $q$ | 观测器阶数（行数） | 01.01.01 |
| $r_0$，$R$ | 固定行数、自由行块；$L=[L_0;R]$ | 01.01.01 |
| $\mathrm{DEC}(q)$ | 阶 $q$ 观测器存在的命题（条件 (5a)(5b)） | 01.01.01 |
| $L$，$LA$ | 观测器行块及其像 | 01.01.01 |

## Subsection 摘要

- **Subsection01_Monotonicity**（阶数单调性）：Claim 1（补零构造与逐块恒等式）。

## 与其他 Section 的关系

| 方向 | 关系 |
|---|---|
| 前驱 | 无 |
| 后继 | 03、04 |
| 被依赖的接口 | `R00_01_03_Monotonicity`、`DEC`、`fromRows_zero_mul` |
