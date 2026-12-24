# 读懂基础理论库

[LeanArchitect 节点与证明](../../generated/foundations.md) · [两类依赖](../../generated/foundations.graph.md) · [验收与导出](../../management/Foundations.md)

需要判断一个命题是否忠实于数学问题时，先从 [Statements](Statements.lean) 出发。需要复用已经证明的结果时，从 [Main](Main.lean) 查找领域入口。需要复核某个输出类型是否和原规格一致时，查看[逐项目标审计](../Audit/Foundations.lean)。

## 按后续问题选最小依赖

| 后续问题 | 首选入口 | 已经可以使用的内容 |
|---|---|---|
| 压缩前后比较行空间 | [行空间作用](../LinearAlgebra/RowSpace/Actions.lean) | 右乘、补零、矩阵束的像与同余 |
| 保留固定行、删除冗余自由行 | [任意域选行](../LinearAlgebra/RowSpace/Selection.lean) · [可行性转移](../Observer/Optimization/Selection.lean) | 选取原自由行的互异下标，数量等于秩增量 |
| 研究可观测部分 | [定义](../ControlTheory/Observability/Definitions.lean) · [不变性](../ControlTheory/Observability/Invariance.lean) | 任意域上的滤过与稳定性 |
| 在新判据中引用原问题 | [模型定义](../Observer/Model/Definitions.lean) | 固定行、自由行、两条秩条件、可行性 |
| 给定判定器后求最小可行行数 | [搜索规格](../Algorithm/BinarySearch/Statements.lean) · [整数窗口](../Observer/Search/Statements.lean) | 自然数二分与整数窗口的区别 |
| 证明复杂度上界 | [输入编码](../Complexity/InputEncoding/Definitions.lean) | 总位长、最大位长及可选成本参数 |
| 转换模型并恢复解 | [统一规格](../Observer/Reductions/UniformStatements.lean) · [证明](../Observer/Reductions/Uniform.lean) | 依赖和上的多项式归约 |
| 核查最优构造的输出 | [输出类型与关系](Interfaces.lean) · [证明](Bridges.lean) | 校验空标记，或校验总行数与对应的矩阵 |

## 一次完整的阅读

以整数窗口为例。在 Observer.Search.Statements 中先读 integerSearch_correct_statement。决定正确性的三件事分别是空结果、非空结果的最小性和判定器调用次数。转到 [Observer.Search.Main](../Observer/Search/Main.lean) 的 integerSearch_correct 可看到对空窗口的单独处理。非空分支仅做边界转换，实际二分证明位于 Algorithm.BinarySearch。后续若改变判定器内部算法，只需重新证明它符合 DEC 的约定。

## 拓展约束

- 新声明使用项目内的领域命名空间。避免让目录编号进入公开类型。
- 新定义尽可能接收它需要的最小数学对象。写一般域上的矩阵性质时无需引入 SystemData。
- 核心定理先提供独立 Prop，再提交证明。基础定义与原目标应能在删去本组证明文件后单独编译。
- 实现可以用更强的内部引理。导出符合目标类型的定理，让审计入口只做类型核对。
- 聚合入口只用于阅读和构建。领域内部按需导入具体文件，避免引入形成循环的总入口。
