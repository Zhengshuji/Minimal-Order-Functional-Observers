# 固定阶 DEC（Paper I Algorithm 1）

## 1. 来源

- 数学成果：`03.02.01`（固定阶判定的多项式时间上界；实现对应其图册与证书部分）。
- 旧实现：`q1-functional-observer/verification/algorithms/paper_i/decide.py`。
- 迁移时保持原算法与 UNKNOWN 语义，仅调整 import 路径。

## 2. 输入输出与模型

- 输入：`A, C, L0` 与指定阶数 `q`。
- 模型：行槽模型（`row-slots`）。
- 输出：`FEASIBLE`（带见证并复核 (5a)/(5b)）、`INFEASIBLE`（带精确障碍/证书）或 `UNKNOWN`。

## 3. 程序框图

```mermaid
flowchart LR
  A[压缩与可观测性数据] --> B[图卡枚举 Gr(ω,k)]
  B --> C[图卡线性系统 / 铅笔常秩 / Gram 证书]
  C --> D{精确判据}
  D -- 可行 --> E[有限有理见证搜索]
  D -- 不可行 --> F[图卡障碍/证书]
  E --> G[复原 L 并复核 (5a)(5b)]
  F --> H[INFEASIBLE]
  G --> I[FEASIBLE]
  E -- 未找到 --> J[UNKNOWN]
```

## 4. 实现状态

部分实现：具有精确证书的图册搜索；缺少完整实代数可行性后端。有限搜索失败不能解释为数学不可行。
