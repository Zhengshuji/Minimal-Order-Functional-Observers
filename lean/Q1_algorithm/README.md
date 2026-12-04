# Q1_algorithm：算法与数学理论的对应验证

本目录是 `algorithm/`（Python 参考实现）与 `lean/Q1`（数学形式化）之间的**验证层**。
它不重证数学，也不逐行翻译 Python，而是把三件事连起来：

1. **Spec**：把算法每个阶段的输入、输出与正确性条件写成 Lean 定义；
2. **Algorithm**：用 Lean 的 Spec 刻画算法应满足的关系（DEC 的可靠性、OPT 的最优性、
   FIND 的见证条件），必要时给出可执行函数并证明其 Spec；
3. **Bridge**：把 Spec 与 `Q1` 的定理连接起来，并给 Python 输出提供可检查的证书/向量。

## 三层边界

| 层 | Lean 能做什么 | 不能直接做什么 |
|---|---|---|
| 理论 → Spec | 证明 Spec 与 Q1 定理等价 | 无 |
| Spec → Algorithm | 证明算法满足 Spec（可靠性/完备性/最优性/终止） | 无 |
| Algorithm → Python | 用证书检查器、黄金向量、差分测试约束 Python | 证明任意 Python 代码等于 Lean 算法 |

第三层绝不能靠“Lean 算法正确”自动推出“Python 正确”。本目录采用**证明携带计算**：
Python 输出见证或证书，Lean 检查器验证证书；对纯函数用 Lean 生成的黄金向量做差分。

## 目录

与 `algorithm/` 的 Section/Subsection 一一对应：

```text
Q1_algorithm/
├── All.lean
└── SectionXX_.../
    ├── All.lean
    ├── README.md
    └── SubsectionYY_.../
        ├── README.md
        └── Spec.lean        # 有算法内容时才建
```

## 构建

```bash
cd lean
lake build Q1_algorithm.All
```

`Q1_algorithm` 只 import `Q1`，不反向依赖；`Q1` 的数学证明不受影响。
