# 03.03 ell 参数化方法

本 Subsection 以 $\ell=\operatorname{rank}(AN)$ 为参数整理 Grassmann 坐标卡方法。03.03.01 固定商空间、Grassmann 流形与坐标卡语言，03.03.02 建立固定坐标卡上的判定系统，03.03.03 给出构造与 FPT 上界，03.03.04 给出坐标卡系统的系数位长，03.03.05 给出判定时间。

| Result | 内容 |
|---|---|
| 03.03.01 | Grassmann 坐标卡与商空间表示 |
| 03.03.02 | 低维约化与 Grassmann 坐标卡判定系统 |
| 03.03.03 | 基于 Grassmann 坐标卡的构造与 FPT 复杂度 |
| 03.03.04 | Grassmann 坐标卡系统的系数位长界 |
| 03.03.05 | 固定参数判定的 FPT 复杂度 |

## 阅读顺序

1. [03.03.01 Grassmann 坐标卡与商空间表示](03.03.01_Grassmann坐标卡与商空间表示.md) — 候选空间、商空间、标准坐标卡与坐标块。
2. [03.03.02 低维约化与 Grassmann 坐标卡判定系统](03.03.02_低维约化与Grassmann坐标卡判定系统.md) — 固定坐标卡上的正秩判据与系统等价性。
3. [03.03.04 Grassmann 坐标卡系统的系数位长界](03.03.04_Grassmann坐标卡系统的系数位长界.md) — 坐标卡数据基与 $\beta_\Psi$ 的位长界。
4. [03.03.05 固定参数判定的 FPT 复杂度](03.03.05_固定参数判定的FPT复杂度.md) — 固定参数判定的时间界。
5. [03.03.03 基于 Grassmann 坐标卡的构造与 FPT 复杂度](03.03.03_基于Grassmann坐标卡的构造与FPT复杂度.md) — 采样后的见证恢复与构造上界。

## 内部依赖

- 03.03.01 只固定候选空间、商空间、Grassmann 流形与坐标卡语言，使用 02.05.02 与 02.01.01 的候选空间和行对空间定义；具体判定由 03.03.02 建立。
- 03.03.02 使用 03.03.01 的坐标卡与坐标块、03.01.02 的窗口矩阵与 03.01.03 的 Gram 证书。
- 03.03.03 使用 03.03.02 的判定系统、03.03.04 的位长界、03.03.05 的 FPT 判定界与 03.01.05 的采样提升。
- 03.03.05 使用 03.03.02 的判定系统与 03.03.04 的系数界。

## 外部文献

- Grassmann 流形、标准坐标卡与子式估计见 R. A. Horn, C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013。
- 实代数判定后端见 J. Renegar, “On the computational complexity and geometry of the first-order theory of the reals”, *Journal of Symbolic Computation* 13 (1992), 255–352。
