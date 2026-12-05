# 06.01 几何约化

## 对应理论

- 06.01.01 原始压缩与右块提取：[06.01.01_原始压缩与右块提取](../../../docs/%E6%88%90%E6%9E%9C/06_Kronecker%E7%BB%93%E6%9E%84%E7%BA%A6%E5%8C%96/06.01_%E5%87%A0%E4%BD%95%E7%BA%A6%E5%8C%96/06.01.01_%E5%8E%9F%E5%A7%8B%E5%8E%8B%E7%BC%A9%E4%B8%8E%E5%8F%B3%E5%9D%97%E6%8F%90%E5%8F%96.md)
- 06.01.02 子丛表示与维数公式：[06.01.02_子丛表示与维数公式](../../../docs/%E6%88%90%E6%9E%9C/06_Kronecker%E7%BB%93%E6%9E%84%E7%BA%A6%E5%8C%96/06.01_%E5%87%A0%E4%BD%95%E7%BA%A6%E5%8C%96/06.01.02_%E5%AD%90%E4%B8%9B%E8%A1%A8%E7%A4%BA%E4%B8%8E%E7%BB%B4%E6%95%B0%E5%85%AC%E5%BC%8F.md)

## 从成果到算法

- 06.01.01 落成四个函数：`observability_staircase`（可观测阶梯与秩增量）、`right_block_lengths`（右最小指数）、`coefficient_system`/`filtered_coefficient_chains`（核链坐标）。
- 输出是 06.02 的输入：右块长度、标准坐标、$N$ 与 $[N\ AN]$；06.01.02 的子丛对应是“为什么可以只看核丛类型”的数学依据，没有独立代码。

## 模块

| 模块 | 内容 | 状态 |
|---|---|---|
| `r06_01_01_reduction.py` | `observability_staircase`、`right_block_lengths`、`coefficient_system`、`filtered_coefficient_chains` | 已实现 |

## 状态

本 Subsection 的算法状态以上表为准；未列出的 Result 只有理论文档，没有可执行实现。
