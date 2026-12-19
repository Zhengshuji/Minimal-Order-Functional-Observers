# 03.02 q 参数化方法

本 Subsection 以阶数 $q$ 为参数整理固定阶判定与构造：03.02.01 给出固定阶代数系统与分支等价性，03.02.02 给出采样后的线性未知量恢复与 XP 构造，03.02.03 给出系统系数位长，03.02.04 给出判定时间。位长界与判定时间分开估计，以免用统一多项式掩盖中间对象。

| Result | 内容 |
|---|---|
| 03.02.01 | 固定阶判定系统与等价性 |
| 03.02.02 | 基于秩分解的构造与 XP 复杂度 |
| 03.02.03 | 固定阶系统的系数位长界 |
| 03.02.04 | 固定阶判定的 XP 复杂度 |

## 阅读顺序

1. [03.02.01 固定阶判定系统与等价性](03.02.01_固定阶判定系统与等价性.md) — 联合线性系统、固定阶分支与系统等价性。
2. [03.02.03 固定阶系统的系数位长界](03.02.03_固定阶系统的系数位长界.md) — 清分母后的系数界 $\beta_\Phi$。
3. [03.02.04 固定阶判定的 XP 复杂度](03.02.04_固定阶判定的XP复杂度.md) — 固定阶判定的位操作上界。
4. [03.02.02 基于秩分解的构造与 XP 复杂度](03.02.02_基于秩分解的构造与XP复杂度.md) — 采样后的 $B_H$ 恢复与构造上界。

## 内部依赖

- 03.02.02 使用 03.01.05 的精确采样与共享表示接口，使用 03.02.01 的联合系统，并使用 03.02.03、03.02.04 的位长与判定界。
- 03.02.03 使用 02.05.02 的系统数据位长、03.01.01 的极大子式、03.01.02 的窗口矩阵与 03.01.03 的秩一致判据。
- 03.02.04 使用 03.02.01 的判定系统、03.02.03 的 $\beta_\Phi$，以及 03.01.03 的 Gram 证书。

## 外部文献

- J. Renegar, “On the computational complexity and geometry of the first-order theory of the reals”, *Journal of Symbolic Computation* 13 (1992), 255–352.
- J. Curticapean, *The simple, little and slow things count: on parameterized counting complexity*, PhD thesis, Saarland University；网格插值见 Theorem 1.38。
- 固定阶系统使用的 Cauchy–Binet、子式与行列式估计属于标准线性代数，参考 R. A. Horn, C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013。
