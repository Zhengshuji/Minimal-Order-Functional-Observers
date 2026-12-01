# Lean 模块依赖图

> 与 `docs/成果/索引.md` 是**两张不同的图**：前者回答"证明需要哪些前置成果"，本图回答"编译需要加载哪些模块"。
> 本文件由 `scripts/lean/check_import_graph.py` 的规则约束；P2 起由同名脚本生成模块级邻接表。

## 一、规则（架构规范 §八）

| 来源 | 允许 import（除 Mathlib 外） |
|---|---|
| `Q1.Core` | `Q1.Core` |
| `Q1.Models` | `Q1.Core`、`Q1.Models` |
| `Q1.B00_Common` | `Q1.Core`、`Q1.Models`、`Q1.B00_Common` |
| `Q1.B01_PaperI` | `Q1.Core`、`Q1.Models`、`Q1.B00_Common.API`、`Q1.B01_PaperI` |
| `Q1.B02_PaperII` | `Q1.Core`、`Q1.Models`、`Q1.B00_Common.API`、`Q1.B01_PaperI.API`、`Q1.B02_PaperII` |
| `Q1.B03_PaperV` | `Q1.Core`、`Q1.Models`、`Q1.B00_Common.API`、`Q1.B03_PaperV` |
| `Q1.B04_Kronecker` | `Q1.Core`、`Q1.Models`、`Q1.B00_Common.API`、`Q1.B04_Kronecker` |
| `Q1.Research` | 任一正式模块 + `Q1.Research` |
| `Q1.Examples` | 任一正式模块（不含 `Research`） |
| `Q1.All` | 五个分支入口 + `Research` + `Examples` |

两条硬规则：**B02 与 B04 互不依赖**；**任何分支不得 import `Research`**。

## 二、当前状态（00.01.01 之后）

- `Q1.Core.LinearAlgebra.RankIdentity`：新增的正式模块（00.01.01 的秩恒等式），只依赖 Mathlib；
- `Q1.Core.lean` import 它；`Q1.B00_Common.lean` import 它并 import `Q1.B00_Common.ClaimsCheck`；
- 其余分支仍是空入口。

```
Q1.Core.LinearAlgebra.RankIdentity → Mathlib
Q1.Core → Q1.Core.Basic, Q1.Core.LinearAlgebra.RankIdentity
Q1.B00_Common → Q1.Core.LinearAlgebra.RankIdentity, Q1.B00_Common.ClaimsCheck
Q1.All → 九个入口
```

```
Q1.Core → Q1.Core.Basic
Q1.Models → Q1.Models.BaseData
Q1.Core.Basic → （无）
Q1.Models.BaseData → （无）
Q1.B00…B04 / Research / Examples → （无 import）
Q1.All → 九个入口
```

`Q1.All` 只允许 import 九个入口；它不进入默认构建。

## 三、数学图与 Lean 图不一致时

允许不一致，但必须写原因。典型情形：

- B02 在数学上使用 Paper I 的多个结论，Lean 里只 import `Q1.B01_PaperI.API`——**这是设计，不是遗漏**；
- B03 在数学上使用 00.02.02 的结构界，Lean 里只 import `Q1.B00_Common.API`——同理；
- B04 与 B02 结论相关，但**没有** import 边——这是硬规则。

出现无法解释的不一致时，先改代码或先改规范，不允许"文档说依赖、代码不 import"长期并存。

## 四、检查

```bash
python scripts/lean/check_import_graph.py --self-test
```

`--self-test` 会临时制造一个 `Q1.B01_PaperI` import `Q1.B02_PaperII` 的文件，要求检查器报错；随后删除该文件。CI 每次 push/PR 都运行（不带 `--self-test`，正式检查走真实树）。
