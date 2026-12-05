# 统一算例

`systems/` 存放所有算法共用的输入数据与期望输出。

- `fernando_2026b.json`：Fernando 2026b（arXiv:2609.37992）Section VII 的 8 维算例输入；
- `fernando_2026b.expected.json`：旧求解器给出的期望结果（`q_min = 4`）。

统一输入字段：`A`、`C`、`L0`、可选 `q`、`model`。矩阵元素用整数或分数字符串（如 `"-3/7"`）。
模型名：`row-slots`、`row-full-rank`、`output-independent`。

运行示例：

```bash
python -m algorithm.Section06_Kronecker.main examples/systems/fernando_2026b.json --mode row-slots
```
