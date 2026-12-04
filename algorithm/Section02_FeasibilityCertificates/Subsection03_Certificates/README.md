# 零自由行精确 DEC

## 1. 来源

- 数学成果：`02.03.03`（精确有理判定），依赖 `02.03.01`（零自由行五条等价）。
- 旧实现：`q1-functional-observer/verification/algorithms/paper_i/decide_r0.py`。
- 迁移时保持原算法与返回结构，仅调整 import 路径。

## 2. 输入输出与模型

- 输入：`A ∈ Q^{n×n}`、`C ∈ Q^{p×n}`、`L0 ∈ Q^{r0×n}`，且阶数固定为 `q = r0`。
- 模型：行槽模型（`row-slots`）的零自由行特殊情形。
- 输出：`Decision`，含 `feasible`、`(5a)`、`(5b)`、见证或 Farkas/不相容证书。

## 3. 程序框图

```mermaid
flowchart LR
  A[压缩: H=L0N, G0=L0AN] --> B[取独立列 X, G]
  B --> C[构造多项式左逆线性系统]
  C --> D{精确求解}
  D -- 有解 --> E[正证书: S(λ)Q(λ)=I]
  D -- 无解 --> F[Farkas 不相容证书]
  E --> G[最大子式 gcd 交叉检查]
  F --> G
  G --> H[Decision]
```

## 4. 实现状态

完整（`r0 = q` 情形）。已知边界：当 `H = G0 = 0` 时，旧 `decide.py` 绕过本模块直接返回可行；迁移后需作为回归用例修复。
