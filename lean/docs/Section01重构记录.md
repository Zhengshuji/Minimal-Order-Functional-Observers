# Section 01 分层重构记录

- 日期：2026-12-22
- 范围：`lean/Q1/Section01_ProblemDefinition/` 及八篇 Section 01 成果文档的 §5。
- 参考：`lean/Q1/Section01/preview/` 的分层框架；保留当前分支在 preview 基线之后新增的 `BitLengthAux` 内容与 01.03.02 的编码、实例编码和 TM2 证书内容。

## 框架

每个 Result 按 `Main.lean` / `Definitions.lean` / `Statements.lean` / `Proofs/` / `Internal/` 分层：

- `Main.lean`：只汇总入口，不写定义、命题或证明；
- `Definitions.lean`：对象、变量、类型与编码等定义，不含 theorem/lemma；
- `Statements.lean`：正文目标的独立命题 `abbrev <定理名>_statement : Prop`；
- `Proofs/`：正文目标的证明；每个定理附 `example : <定理名>_statement := @<定理名>`；
- `Internal/`：辅助引理、局部构造和不进入正文索引的技术定义。

## 结果

- 8 个 Result，60 个 Lean 模块，48 个 theorem/proof 配对。
- `python scripts/lean/check_section01_layout.py`：`Static layout OK: 8 results, 60 modules, 48 theorem pairs.`。
- `lake build Q1.Section01_ProblemDefinition.Main`：通过（报告 `Build completed successfully (9115 jobs)`）。
- 与原 `HEAD`（`78d50cb`）对比：原 Section01 的 403 个声明名全部保留；新增 48 个 `_statement` 命题（共 451 个声明名）。原 01.03.02 的编码与机器证书定理未删除，已按上述角色分别移入 `Definitions`、`Proofs/`、`Internal/`。
- Section 02 的 `R02_05_01`、`R02_05_04` 对 01.01.02 的旧导入已改为 `R01_01_02_InputEncoding.Main`。
- `check_dependency_closure.py` 的 claims 扫描已改为递归读取 Result 子目录（适配 `Proofs/`、`Internal/` 嵌套），并在目录登记检查中忽略 `Section01/preview` 参考包。

## 各 Result 的落地情况

| Result | Definitions | Statements | Proofs | Internal |
|---|---|---|---|---|
| 01.01.01 | 系统数据、两条秩条件、可行行数与可观测性定义 | 7 个命题 | ComplexRank、Observability | Feasibility、Observability、RowSpace |
| 01.01.02 | 位长、输入尺度与成本记号 | 10 个命题 | Bounds、InputScale | Bounds、BitLength |
| 01.02.01 | RowSlotModel、RowSlotFamily | 纯定义，无命题 | — | — |
| 01.02.02 | DEC/MINDEC/OPT/FIND 等 | 3 个命题 | Equivalence | Equivalence |
| 01.02.03 | 二分搜索与窗口定义 | 7 个命题 | BinarySearch、Monotonicity | BinarySearch、Monotonicity、SearchUpperBound |
| 01.03.01 | 四类模型与 Mod/ModelFIND | 4 个命题 | FullFree、Necessary | FullFree、Necessary |
| 01.03.02 | 模型归约、实例类、有理数据、编码与 PolyModelReduction | 7 个命题 | Equivalence、Complexity | StackRows、Stack、Accept、Equivalence、RationalModel、BitLength、Encoding、InstanceEncoding、Complexity |
| 01.03.03 | 前端/后端、模型上标问题 | 10 个命题 | ModelLift | ModelOrders |

## 可读性与语义复核改进（同日）

- 48 个 `_statement` 全部补充 `/-- ... -/` 数学说明：原文条目标号、纸面陈述、形式化约定与覆盖范围；特别是 01.02.02/01.03.03 的 `MINFIND` 存在性约定、01.03.02 固定维度复杂度量词与 G1、01.02.03 自然数窗口限制均有明确注释。
- 8 个 `Definitions.lean` 开头加入“数学记号对照”表，说明纸面记号与 Lean 对象、`WithTop ℕ` 的 `⊤`、`q-r0` 截断、整数/有理编码范围等。
- 8 个 `Main.lean` 补充阅读顺序、文件职责与已知缺口；01.03.02 额外列出 9 个 `Internal/` 模块的职责和量词状态。
- `Proofs/Monotonicity.lean`、`Proofs/BinarySearch.lean`、`Proofs/Equivalence.lean`、`Proofs/ModelLift.lean` 增加对应纸面证明子步骤的中文注释；`Proofs/Complexity.lean` 标明固定维度量词。
- 新增 [Section01语义复核](Section01语义复核.md)，把独立陈述、证明、编译、语义复核与覆盖范围分开登记；成果文档 §5 增加 Lean 文件直接链接与该表链接。
- 构建复核：`lake build Q1.Section01_ProblemDefinition.Main` 通过（9115 jobs）；`python scripts/lean/check_section01_layout.py` 报告 8 个 Result、60 个模块、48 个 theorem/proof 配对。

## 检查命令

```bash
python scripts/lean/check_section01_layout.py
cd lean && lake build Q1.Section01_ProblemDefinition.Main
```

`check_section01_layout.py` 的静态规则包括：只允许 `Main`、`Definitions`、`Statements`、`Proofs/`、`Internal/`；Definitions 不写 theorem/lemma；Statements 只含命题类型且只依赖 Definitions；Proofs 中每个定理与 Statements 中的 `_statement` 一一对应并有 example；非 Main 的外部 Result 依赖被拒绝。

## 2026-12-22 复核（对照最新组织规范）

- `python scripts/lean/check_section01_layout.py`：`Static layout OK: 8 results, 60 modules, 48 theorem pairs.`
- `lake build Q1.Section01_ProblemDefinition.Main`：通过，`Build completed successfully (9115 jobs)`。
- 仅导入 `Q1.Section01_ProblemDefinition.Main` 的核查模块对 48 个目标定理执行 `#print axioms`：全部成功，公理依赖仅为 `propext`、`Classical.choice`、`Quot.sound`。
- 检查 active tree 中对 Section01 的 import：不存在非 `Main` 的跨 Result Section01 导入（排除 `archieve` 与 `Section01/preview` 参考包）。
- 检查 `Main.lean`：8 个入口均无 `theorem/lemma/def/abbrev/structure/inductive/instance/class` 声明；01.02.01 按纯定义例外只保留 `Definitions.lean` 与 `Main.lean`。
- 检查 `Tools/`：没有导入任何 Section01 Result；所有既有定义、命题、证明与内部依赖保持原名。
- 语义复核结论仍见 [Section01语义复核](Section01语义复核.md)：01.02.02、01.02.03、01.03.02、01.03.03 的原有差异尚未因本次编译通过而消除；编译通过不等于数学目标已完成语义验收。`results.json` 的 Result 级状态本轮未改动。
- `check_dependency_closure.py`、`check_mapping.py`、`check_no_placeholders.py`、`check_import_graph.py` 均通过；`check_docs.py` 的旧格式异常和 `check_structure.py` 的 README 缺条仍与 Section01 无关。
