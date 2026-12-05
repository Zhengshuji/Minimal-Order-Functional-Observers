# 06.03 行槽模型与复杂度

## 对应理论

- 06.03.01 行槽模型的最小阶：[06.03.01_行槽模型的最小阶](../../../docs/%E6%88%90%E6%9E%9C/06_Kronecker%E7%BB%93%E6%9E%84%E7%BA%A6%E5%8C%96/06.03_%E8%A1%8C%E6%A7%BD%E6%A8%A1%E5%9E%8B%E4%B8%8E%E5%A4%8D%E6%9D%82%E5%BA%A6/06.03.01_%E8%A1%8C%E6%A7%BD%E6%A8%A1%E5%9E%8B%E7%9A%84%E6%9C%80%E5%B0%8F%E9%98%B6.md)
- 06.03.02 三种阶数约定：[06.03.02_三种阶数约定](../../../docs/%E6%88%90%E6%9E%9C/06_Kronecker%E7%BB%93%E6%9E%84%E7%BA%A6%E5%8C%96/06.03_%E8%A1%8C%E6%A7%BD%E6%A8%A1%E5%9E%8B%E4%B8%8E%E5%A4%8D%E6%9D%82%E5%BA%A6/06.03.02_%E4%B8%89%E7%A7%8D%E9%98%B6%E6%95%B0%E7%BA%A6%E5%AE%9A.md)
- 06.03.03 位复杂度账本：[06.03.03_位复杂度账本](../../../docs/%E6%88%90%E6%9E%9C/06_Kronecker%E7%BB%93%E6%9E%84%E7%BA%A6%E5%8C%96/06.03_%E8%A1%8C%E6%A7%BD%E6%A8%A1%E5%9E%8B%E4%B8%8E%E5%A4%8D%E6%9D%82%E5%BA%A6/06.03.03_%E4%BD%8D%E5%A4%8D%E6%9D%82%E5%BA%A6%E8%B4%A6%E6%9C%AC.md)
- 06.03.04 主定理与复杂度状态：[06.03.04_主定理与复杂度状态](../../../docs/%E6%88%90%E6%9E%9C/06_Kronecker%E7%BB%93%E6%9E%84%E7%BA%A6%E5%8C%96/06.03_%E8%A1%8C%E6%A7%BD%E6%A8%A1%E5%9E%8B%E4%B8%8E%E5%A4%8D%E6%9D%82%E5%BA%A6/06.03.04_%E4%B8%BB%E5%AE%9A%E7%90%86%E4%B8%8E%E5%A4%8D%E6%9D%82%E5%BA%A6%E7%8A%B6%E6%80%81.md)

## 从成果到算法

- 06.03.01 落成 `solve_row_slots`/`solve_full_rank`：从 DP 的可达维数生成阶谱，行槽模型补零，行满秩/输出独立用双边区间。
- 06.03.02 落成 `lift`（压缩行对提升回原始行）与 `verify_observer`（原始 (5a)/(5b) 的 Smith 验证）。
- 06.03.03 的位账本、06.03.04 的主定理没有新的数学代码：`main.solve_instance` 只做编排；位复杂度仍是候选，代码不声称多项式位时间。

## 模块

| 模块 | 内容 | 状态 |
|---|---|---|
| `r06_03_01_min_order.py` | `solve_row_slots`、`solve_full_rank` | 已实现 |
| `r06_03_02_witness_recovery.py` | `lift`、`verify_observer` | 已实现 |
| `main.py` | `solve_instance`、CLI | 入口/编排 |

## 状态

本 Subsection 的算法状态以上表为准；未列出的 Result 只有理论文档，没有可执行实现。
