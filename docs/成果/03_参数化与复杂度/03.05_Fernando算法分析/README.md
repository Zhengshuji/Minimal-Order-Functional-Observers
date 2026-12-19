# 03.05 Fernando 算法分析

本 Subsection 分析 Fernando 的 FODC 最小阶计算路径。03.05.01 以 arXiv:2609.37992v3 为主，整理链空间、前缀判据和规模为分析所需的接口，补充仓库中的证书、随机见证与确定性回退细节，并分析确定性直接展开的位复杂度；03.05.02 给出其依靠的精确谱秩与系数检验子程序。

| Result | 内容 |
|---|---|
| 03.05.01 | Fernando FODC 最小阶算法的实现与位复杂度 |
| 03.05.02 | FODC 精确谱秩与系数检验 |

## 阅读顺序

1. [03.05.02 FODC 精确谱秩与系数检验](03.05.02_FODC精确谱秩与系数检验.md) — 最小秩、有限数域秩与系数秩一检验。
2. [03.05.01 Fernando FODC 最小阶算法的实现与位复杂度](03.05.01_FODC最小阶算法的实现与位复杂度.md) — 链空间接口、FODC 实现细节与直接展开位复杂度。

03.05.02 以矩阵束和前缀数据为独立输入，不依赖 03.05.01；03.05.01 调用其确定性子程序，因此先读 03.05.02。

## 外部文献与仓库

- T. Fernando, “Complete Characterization of Minimum-Order Functional Observers from Darouach to Luenberger,” arXiv:2609.37992v3, 2026；链空间与最小阶公式见 Section VII–VIII，Theorem 11、Lemma 6、Theorem 12 与 Algorithm 2。
- T. Fernando, *FODC: Functional Observer Design Calculator*, V2.0.0，仓库 <https://github.com/tyronefernando00-design/FODC>（核对 commit `547f351bcd90dac43fbaf2539eb51cbd9faa2e85`）；核心实现见 `solver_src/min_order_formula_v2.py`。
- 精确有理线性代数与多项式矩阵最小秩的标准参考见 03.01.01 的 README；仓库的精确谱秩子程序另见 03.05.02。
- 03.05.01 的最坏情况上界针对使用 03.05.02 确定性接口的替代实现；FODC 软件若触发随机子程序失败、列数上限或时间上限，会抛出 `FormulaError`，上述上界不保证其必定成功返回。
