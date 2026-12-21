# 06.04 区域最优解搜索

| 阅读顺序 | 定义 | 依赖 |
|---|---|---|
| [06.04.01_全谱上界与区域逐阶判定](06.04.01_全谱上界与区域逐阶判定.md) | S 为允许集，F 为延拓，q 为规定行基与自由行的合计行数 | 01.01.01 与全谱行槽求解器 |
| [06.04.02 闭右半平面的商空间判据与最小阶搜索](06.04.02_闭右半平面的商空间判据与最小阶搜索.md) | T 为商算子，H 条件采用实 Lyapunov 方程 | 06.04.01 |
| [06.04.03 闭右半平面的线性矩阵不等式与最小秩](06.04.03_闭右半平面的线性矩阵不等式与最小秩.md) | Q 的秩为设计阶数 | 06.04.01、06.04.02 |
| [06.04.04 可行核的极大性与规定行谱下界的可达性](06.04.04_可行核的极大性与规定行谱下界的可达性.md) | 最大禁区秩亏与可行核 | 06.04.01、06.04.03 |
| [06.04.05 闭右半平面的固定投影最小阶与临界稳定化](06.04.05_闭右半平面的固定投影最小阶与临界稳定化.md) | 固定投影的两种候选阶数 | 06.04.01、06.04.02、06.04.04 |
| [06.04.06 闭右半平面的单方向投影搜索与最小阶](06.04.06_闭右半平面的单方向投影搜索与最小阶.md) | 单方向链长二分与最小阶 | 06.04.02、06.04.05 |

## 文献综述与参考文献

矩阵延拓在正文自证。实多项式系统判定可参阅下列文献。

[1] BASU S, POLLACK R, ROY M F. Algorithms in real algebraic geometry[M]. 2nd ed. Berlin: Springer, 2006.

[2] CANNY J. Some algebraic and geometric computations in PSPACE[C]//Proceedings of the Twentieth Annual ACM Symposium on Theory of Computing. 1988: 460–467. DOI 10.1145/62212.62257.

[3] Encyclopedia of Mathematics. Routh–Hurwitz criterion[EB/OL]. https://encyclopediaofmath.org/wiki/Routh-Hurwitz_criterion.
