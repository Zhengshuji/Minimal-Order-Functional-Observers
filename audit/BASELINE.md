# 审计基准（PR-0）

本文件固定本轮审计的**输入版本、方法、统计口径与已知局限**。所有后续映射与缺口登记都以它为准。

## 一、输入版本

| 仓库 | 分支 / commit | 本轮用途 |
|---|---|---|
| `q1-functional-observer` | `main` @ `77dcc30e` | Paper I / II / V 的 Lean 源码（`Q1Paper/`） |
| `q1-test-temp` | `main` @ `a2b058f3` | Kronecker 主线；本轮只取 `workspace/kronecker/lean/MyProof/Pinned*.lean` 的 14 个活动模块 |
| `Minimal-Order-Functional-Observers` | 本提交所在版本 | 成果文档（37 篇）与本次审计产物 |

工具链：`leanprover/lean4:v4.35.0`（`lean-toolchain`），Mathlib 由 `lake-manifest.json` 固定。**本轮没有运行 `lake build`，也没有运行 `#print axioms`**——所有 Lean 状态来自源码静态提取，属于"登记"，不是"重跑验证"。

## 二、方法

`scripts/lean_audit.py`（本仓库，可复现）：

1. 遍历两棵 Lean 树的所有 `*.lean`；
2. 剥离 `--` 与 `/- -/` 注释后，按正则提取 `theorem` / `lemma` / `def` / `abbrev` / `structure` / `class` / `instance` / `inductive` 声明（名字 + 起始行 + 类型前 400 字符）；
3. 提取 `import` 行，建立**本树内部**的导入边（Mathlib 等外部依赖不入图）；
4. 在剥离注释的文本上统计 `sorry` / `admit` / `axiom`。

复现命令：

```bash
python scripts/lean_audit.py \
  --paper <q1-functional-observer 检出目录> \
  --kron  <？？？/workspace/kronecker/lean/MyProof> \
  --out   audit
```

## 三、统计结果

| 指标 | 数值 |
|---|---|
| Lean 文件 | 243（`Q1Paper` 229 + Kronecker 活动模块 14） |
| 代码行 | 38 413（36 051 + 2 362） |
| 声明 | 1 812（1 703 + 109） |
| 声明种类 | theorem 1364、def 353、lemma 53、structure 21、abbrev 16、inductive 5 |
| 内部 import 边 | 521 |
| 环 | 0 |
| `sorry` / `admit` / `axiom` | 0 / 0 / 0 |
| 无声明的文件 | 40（纯 import、Read 入口或文档） |

产物：

- `LEAN_FILE_INVENTORY.csv`：每个文件一行（模块名、路径、行数、声明数、import 数、sorry 计数、命名空间、import 列表）；
- `LEAN_DECLARATION_INDEX.csv`：每个声明一行（文件、行号、种类、名字、命名空间、类型片段）；
- `LEAN_IMPORT_GRAPH.md`：入度最高的模块与环检测结果。

## 四、已知局限（不掩盖）

1. **正则提取不等于 Lean 解析**：`@[to_additive]` 等属性生成的声明、`example`、匿名的 `instance` 可能漏记；跨行书写的声明名或类型可能被截断。CSV 用于**索引与对照**，逐条结论仍以源码和（将来的）`#check` 为准。
2. **未展开 Mathlib 传递依赖**：本文的"依赖"只指本树内部 import。
3. **Kronecker 只含 14 个活动模块**：`q1-test-temp` 的 `archive/`、`trash/`、历史 attempt 未计入；这与"当前主链"的口径一致。
4. **未验证构建**：`sorry`/`axiom` 为 0 只说明源码文本中没有这些记号；是否依赖额外公理、是否有编译期问题，需要 `lake build` + `#print axioms`（下一阶段）。
5. 文件数与本轮之前文档里的"230 个 Lean 文件"略有差异：以 `*.lean` 递归计数并排除非 Lean 资源后为 229（`Q1Paper/`）+ 14（Kronecker）。

## 五、结论

- 旧 Lean 树**没有未完成的占位证明**（0 sorry/admit/axiom），这一点与旧 README 的声明一致；
- 但"没有 sorry"不等于"论文命题已被准确形式化"——PR-1（`00.01.01_CLAIM_AUDIT.md`）给出了第一个反例：Claim 2 的登记用了同域版本，而论文的实设计/复谱接口需要另一条链。
