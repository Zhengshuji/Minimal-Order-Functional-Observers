# 06.05 矩阵分解与不变子空间降阶

[返回章首页](../README.md) · 固定覆盖的反馈构造见本节 06.05.04。允许全局选择时，稳定可观测秩阈值的完全性见[06.06.02 §4](../06.06_闭右半平面的实数存在论完全性/06.06.02_相邻两阶与稳定可观测秩的完全性.md)。

本节直接从系统与规定行构造母空间。先确定哪些坐标能同时删除，再研究怎样选择误差动力学以实现最优降阶。无需先求全谱最小阶见证。

## 阅读顺序与依赖

| 顺序 | 文档 | 主要依赖 |
|---|---|---|
| 1 | [区域最小阶问题的母空间与联合矩阵分解](06.05.01_区域最小阶问题的母空间与联合矩阵分解.md) | 01.01.01 |
| 2 | [闭右半平面的稳定延拓与最小可观测秩](06.05.02_闭右半平面的稳定延拓与最小可观测秩.md) | 06.05.01、06.04.01 |
| 3 | [稳定 Type I 动态覆盖与最小阶差距](<06.05.03_稳定 Type I 动态覆盖与最小阶差距.md>) | 06.05.02、06.04.01 |
| 4 | [固定动态覆盖的稳定化判据与反馈构造](06.05.04_固定动态覆盖的稳定化判据与反馈构造.md) | 06.05.03、06.04.02 |

## 定义表

| 记号 | 含义 |
|---|---|
| $W,m$ | 母空间及其维数 |
| $M$ | 规定行在母行基下的坐标 |
| $H,G$ | 母行基的两个压缩矩阵 |
| $F_0+KB$ | 满足压缩等式的全部实延拓 |
| $Q$ | 保留行坐标的满行秩矩阵 |
| $\mathcal V$ | 可删除子空间，即 $\ker Q$ |
| $\mathcal O_K$ | 延拓与规定行坐标组成的辅助可观测性矩阵 |

## 文献综述与参考文献

原问题的秩模型沿用 [01.01 的文献综述](../../01_问题定义及问题基本性质/01.01_原问题的描述/README.md)。本节的分块、延拓和最优值等价性均在正文证明。尚未给出对所有稳定参数求全局最小可观测秩的高效算法。


## 与最小动态覆盖的对应

对 06.05.02 作转置，按 Varga [3] §III 的输入块顺序置
$$
A_d=F_0^\top,\quad B_2=B^\top,\quad B_1=M^\top,\quad X=K^\top,\qquad
A_X=A_d+B_2X.
$$
则
$$
\mathcal O_K^\top=[B_1,A_XB_1,\ldots,A_X^{m-1}B_1].
$$
所以最小可观测秩等于在 $A_X$ Hurwitz 的约束下最小化 $(A_X,B_1)$ 的可达子空间维数。目标输入 $B_1$ 固定，正好对应 Type I 的反馈结构。Varga §II 的 Type II 还允许前馈改变目标输入，且该节两个输入块的角色与 §III 互换。不能未经证明就替换原问题。

### 既有结果与尚需核对的环节

| 来源 | 已核对的内容 | 对本节的意义 |
|---|---|---|
| Roman 与 Bullock [1] | IEEE 摘要区分最小稳定阶与任意指定极点，采用部分实现 | 需逐式比较测量直通项、动态阶与本项目的规定行秩目标 |
| Kimura [2] | 摘要以动态覆盖研究两类观测器，给出任意指定极点下的阶数界 | 动态覆盖用于观测器降阶已有先例 |
| Varga [3] | 原文 §I、§V 区分两种覆盖，讨论稳定化和构造选择的非唯一性 | 可用于求无稳定约束的下界与候选反馈。§V 主体处理 Type II，并指出 Type I 可作类似处理 |
| Fernando [4] | 预印本摘要按阶研究代数与谱条件 | 应比较谱量词、功能可观测性假设及阶数定义，不能凭标题断定同题 |

### 可据此采用的最优性检查

设 $d_0$ 为去掉 Hurwitz 限制后的最小可达维数。由可行集合包含关系，$d_0\le k_*$。若找到完整闭环 Hurwitz 且可达维数恰为 $d_0$ 的反馈，则由 06.05.02 可恢复全局最优设计。若某个最小覆盖的稳定化失败，仍需判断其他同维覆盖。只有排除全部同维候选后，才可提高下界。上述文献核对尚不足以判定这一完整搜索是否已有通用高效算法。

### 参考文献

[1] ROMAN J R, BULLOCK T E. [Design of minimal order stable observers for linear functions of the state via realization theory](https://doi.org/10.1109/TAC.1975.1101061)[J]. IEEE Transactions on Automatic Control, 1975, 20(5): 613–622.

[2] KIMURA H. [Geometric structure of observers for linear feedback control laws](https://doi.org/10.1109/TAC.1977.1101623)[J]. IEEE Transactions on Automatic Control, 1977, 22(5): 846–855.

[3] VARGA A. [Reliable algorithms for computing minimal dynamic covers](https://elib.dlr.de/12000/1/varga_cdc03p2cor.pdf)[C]//IEEE Conference on Decision and Control. 2003.

[4] FERNANDO T. [Complete Characterization of Minimum-Order Functional Observers from Darouach to Luenberger](https://arxiv.org/abs/2609.37992)[EB/OL]. arXiv:2609.37992, 2026.
