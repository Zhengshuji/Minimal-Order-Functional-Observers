# Kronecker 求解器（DEC / OPT / FIND）

## 1. 来源

- 数学成果：`06.03.01`–`06.03.04`（Kronecker 约化、行槽最小阶、三种阶数约定、位复杂度）。
- 旧实现：`q1-test-temp/workspace/kronecker/verification/general_solver/q1_paper2_general.py`（commit `a2b058f3`）。
- 迁移时保持原算法，文件改名为 `solver.py`。

## 2. 输入输出与模型

- 输入 JSON：`{"A": [[...]], "C": [[...]], "L0": [[...]], "q": 4}`；`q` 可省略以计算 OPT。
- 模型：`paper-ii`（行槽）、`row-full-rank`、`output-independent`。
- 输出：模式、可观测性数据、可行阶谱、`q_min`、DEC 结果、见证 `L`、原始 (5a)/(5b) 的 Smith 形式验证。

## 3. 程序框图

```mermaid
flowchart LR
  A[输入 A,C,L0] --> B[可观测性阶梯与右最小指标]
  B --> C[核链坐标 / 过滤系数链]
  C --> D[允许截面与秩分层]
  D --> E[分裂型动态规划]
  E --> F[精确有理见证恢复]
  F --> G[原始 (5a)/(5b) Smith 验证]
  G --> H[DEC/OPT/FIND 输出]
```

## 4. 实现状态

完整实现（论文模型内）。当前为单文件求解器，DEC/OPT/FIND 尚未拆分为独立模块；拆分在后续重构阶段进行。

## 运行

```bash
export PYTHONPATH=python
python kronecker/solver.py --self-test
python kronecker/solver.py --example
python kronecker/solver.py ../examples/systems/paper_ii_appendix.json --mode paper-ii --output /tmp/result.json
```
