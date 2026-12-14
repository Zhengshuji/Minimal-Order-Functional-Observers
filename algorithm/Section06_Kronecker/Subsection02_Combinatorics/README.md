# 06.02 组合判据与动态规划

## 对应理论

- 06.02.01 固定分裂型的选列判据：[06.02.01_固定分裂型的选列判据](../../../docs/%E6%88%90%E6%9E%9C/06_Kronecker%E7%BB%93%E6%9E%84%E7%BA%A6%E5%8C%96/06.02_%E7%BB%84%E5%90%88%E5%88%A4%E6%8D%AE%E4%B8%8E%E5%8A%A8%E6%80%81%E8%A7%84%E5%88%92/06.02.01_%E5%9B%BA%E5%AE%9A%E5%88%86%E8%A3%82%E5%9E%8B%E7%9A%84%E9%80%89%E5%88%97%E5%88%A4%E6%8D%AE.md)
- 06.02.02 前缀判据：[06.02.02_前缀判据](../../../docs/%E6%88%90%E6%9E%9C/06_Kronecker%E7%BB%93%E6%9E%84%E7%BA%A6%E5%8C%96/06.02_%E7%BB%84%E5%90%88%E5%88%A4%E6%8D%AE%E4%B8%8E%E5%8A%A8%E6%80%81%E8%A7%84%E5%88%92/06.02.02_%E5%89%8D%E7%BC%80%E5%88%A4%E6%8D%AE.md)
- 06.02.03 动态规划与压缩：[06.02.03_动态规划与压缩](../../../docs/%E6%88%90%E6%9E%9C/06_Kronecker%E7%BB%93%E6%9E%84%E7%BA%A6%E5%8C%96/06.02_%E7%BB%84%E5%90%88%E5%88%A4%E6%8D%AE%E4%B8%8E%E5%8A%A8%E6%80%81%E8%A7%84%E5%88%92/06.02.05_%E5%8A%A8%E6%80%81%E8%A7%84%E5%88%92%E4%B8%8E%E7%8A%B6%E6%80%81%E5%8E%8B%E7%BC%A9.md)

## 从成果到算法

- 06.02.01 落成 `r06_02_01_fixed_type.py`：`rank_strata`/`rank_at_roots` 做精确根分层，`independent_representatives` 做拟阵交，`representatives_at_roots`/`full_column_rank_everywhere` 检查逐点独立。
- 06.02.02 的前缀判据与 06.02.03 的 DP 共用 `Sections` 类：`profile` 算 $(g,c,D)$，`splitting_layers`/`dimensions` 做状态压缩与回溯。前缀条件体现在 `profile` 的嵌套假设中，没有单独文件。

## 模块

| 模块 | 内容 | 状态 |
|---|---|---|
| `r06_02_01_fixed_type.py` | 秩分层、独立代表、选列 | 已实现 |
| `r06_02_03_dp.py` | `Sections`（profile/DP/维数） | 已实现（含 06.02.02） |

## 状态

本 Subsection 的算法状态以上表为准；未列出的 Result 只有理论文档，没有可执行实现。
