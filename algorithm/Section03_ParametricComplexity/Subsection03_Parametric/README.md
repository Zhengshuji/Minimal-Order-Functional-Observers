# 固定参数 FPT DEC（Paper I Algorithm 2）

## 1. 来源

- 数学成果：`03.03.01`（固定参数可解性）。
- 旧实现：`q1-functional-observer/verification/algorithms/paper_i/fpt.py`。
- 迁移时保持原算法与有限网格搜索，仅调整 import 路径。

## 2. 输入输出与模型

- 输入：`A, C, L0` 与指定阶数 `q`。
- 模型：行槽模型（`row-slots`）。
- 输出：`FEASIBLE`（带见证）、`INFEASIBLE`（精确判据）或 `UNKNOWN`。

## 3. 程序框图

```mermaid
flowchart LR
  A[FPT 约化: N, T, S, V, W0] --> B[商空间 V/W0 的 Grassmann 图卡]
  B --> C[图卡参数化与 Ψ 求值]
  C --> D[有限网格搜索]
  D -- 找到见证 --> E[复原 L 并复核]
  D -- 未找到 --> F[UNKNOWN]
```

## 4. 实现状态

部分实现：参数化约化与图册完整，默认只在 `grid=(-1,0,1)` 上搜索；缺少完整实代数判定后端。不能声称已实现理论 FPT 复杂度界。
