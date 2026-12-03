# 统一算例

`systems/` 存放所有算法共用的输入数据与期望输出。

- `paper_ii_appendix.json`：Paper II 附录八维算例输入；
- `paper_ii_appendix.expected.json`：旧求解器给出的期望结果（`q_min = 4`）。

统一输入字段：`A`、`C`、`L0`、可选 `q`、`model`。矩阵元素用整数或分数字符串（如 `"-3/7"`）。
