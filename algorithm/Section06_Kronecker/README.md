# Section06 Kronecker：结构约化与行槽求解

## 模块

| 模块 | 对应成果 | 内容 |
|---|---|---|
| `Subsection01_GeometricReduction/r06_01_01_reduction.py` | 06.01.01 | 可观测阶梯、右块、系数系统、核链 |
| `Subsection02_Combinatorics/r06_02_01_fixed_type.py` | 06.02.01 | 秩分层、参考子式、独立代表、选列 |
| `Subsection02_Combinatorics/r06_02_03_dp.py` | 06.02.02–03 | 允许截面、profile、分裂度 DP |
| `Subsection03_RowSlotComplexity/r06_03_01_min_order.py` | 06.03.01–02 | 行槽最小阶、行满秩/输出独立阶谱 |
| `Subsection03_RowSlotComplexity/r06_03_02_witness_recovery.py` | 06.03.02 | 见证提升、原始 (5a)(5b) 验证 |
| `main.py` | 06.03.04 | `solve_instance` / CLI 编排 |

06.03.03（位复杂度账本）是候选理论结果，没有独立算法模块。

## 运行

在仓库根目录：

```bash
python -m algorithm.Section06_Kronecker.main --self-test
python -m algorithm.Section06_Kronecker.main --example
python -m algorithm.Section06_Kronecker.main examples/systems/fernando_2026b.json --mode row-slots
```

模型名：`row-slots`（默认）、`row-full-rank`、`output-independent`。

## 实现状态

- 结构、DP、见证恢复：完整（论文模型内，Fernando 2026b 八维算例 `q_min=4` 通过）；
- 位复杂度：只到候选账本，代码不声称多项式位时间；
- DEC/OPT/FIND 的分离：`solve_instance` 内按模式分派，`decide`/`optimize` 不构造见证。
