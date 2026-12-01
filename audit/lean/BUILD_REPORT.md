# Lean 构建报告（P1）

> 运行环境：WSL2 内 `leanprover/lean4:v4.35.0`，`lake` 来自 `~/.elan/bin`。
> 仓库源码位置：`lean/`（唯一）。为了让首次构建不必重新下载 Mathlib，本次验证把 `lean/` 复制到
> `/tmp/q1lean`，并把 `.lake/packages` 指向已有检出；**仓库本身只有标准配置**，CI 用
> `lake exe cache get` + `lake build` 复现。

## 一、结果

| 目标 | 结果 | 作业数 |
|---|---|---|
| `lake build Q1Core` | 成功 | 7（含 Mathlib 依赖） |
| `lake build Q1Models` | 成功 | 同上 |
| `lake build Q1B00 Q1B01 Q1B02 Q1B03 Q1B04 Q1Research Q1Examples Q1All` | 成功 | 21 |

输出摘要：

```
✔ Built Q1.Core.Basic
✔ Built Q1.Models.BaseData
✔ Built Q1.Models
✔ Built Q1.Core
Build completed successfully (7 jobs).

✔ Built Q1.B00_Common … Q1.B04_Kronecker … Q1.All
Build completed successfully (21 jobs).
```

## 二、已修正的问题

1. 入口模块最初把 `/-! -/` 文档块放在 `import` 之前，Lean 报
   `invalid 'import' command, it must be used in the beginning of the file`；
   已改为 import 在前、文档块在后（`Q1/Core.lean`、`Q1/Models.lean`、`Q1/All.lean`）。
2. `lakefile.toml` 使用 `roots` 声明每个 target 的入口模块，避免 `globs` 在空目录上的歧义。

## 三、策略检查

```bash
python scripts/lean/check_import_graph.py --self-test
python scripts/lean/check_no_placeholders.py
```

- 自测：临时文件 `Q1/B01_PaperI/_ProbeViolation.lean`（`import Q1.B02_PaperII`）必须被抓到；
- 占位符：正式区 `sorry`/`admit`/`axiom` 必须为 0；`Research/` 单独报告。

## 四、未做

- 没有迁移任何旧声明（P2 起）；
- 没有跑 `#print axioms`（当前没有正式定理可审计）；
- GitHub 上的 `lean` workflow 首次运行需要拉取 Mathlib cache，耗时以 CI 记录为准。
