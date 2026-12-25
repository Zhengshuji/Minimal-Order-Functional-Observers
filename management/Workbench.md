# Windows ↔ WSL Lean 工作台

[维护入口](README.md) · [Lean 验收与迁移](Foundations.md)

所有 Windows/WSL 本地操作统一由脚本 [scripts/lean/workbench.py](../scripts/lean/workbench.py) 管理。
它合并了原先分散的 `tools/verify.py`、`tools/verify.sh`、`scripts/lean/sync_view.py`
及各类 `.verify/*.sh` 临时脚本。旧的 `tools/verify.py`、`tools/verify.sh`、`tools/verify.cmd`
仍保留为兼容入口，但只转发到 `workbench.py check`。

## 两个工作区、一个 Lean 缓存

- **Windows 工作区**（仓库根目录）：编辑源码、文档、脚本的地方，Git 分支和 HEAD 以这里为准。
- **WSL 工作区**：`~/WorkSpace/lean4/Minimal-Order-Functional-Observers`。它既是 `leanblueprint web`
  的工作副本，也是 `lake build` / `lake env lean` 的验证副本。
- **共享 Lean 缓存**：WSL 工作区的 `.lake` 是指向 `~/q1-lake` 的符号链接。
  不再另设 `~/q1-build` 构建镜像；`.lake` 属于机器本地缓存，不进入源码同步。

## 命令

在 Windows 仓库根目录运行（脚本会自动转交 WSL 中的 `python3`）：

```sh
python scripts/lean/workbench.py status
python scripts/lean/workbench.py sync
python scripts/lean/workbench.py check
python scripts/lean/workbench.py check --only Q1/Observer/Compression/Statements.lean
python scripts/lean/workbench.py check --target Q1.Audit.Section02
python scripts/lean/workbench.py web
python scripts/lean/workbench.py clean-git
```

| 命令 | 作用 |
|---|---|
| `status` | 显示 Windows/WSL 的分支、HEAD、变更路径和共享缓存状态；提交必须一致 |
| `sync` | 双向同步：先回传 WSL 蓝图生成物，再把 Windows 工作树镜像到 WSL，并对齐分支/HEAD/索引 |
| `check` | `sync` 后在 WSL 中运行 `lake build`；默认目标 `Q1`。`--only FILE` 运行 `lake env lean FILE` |
| `web` | `sync` 后运行 `lake build :blueprint`、`leanblueprint web`，并把生成物回传 Windows |
| `push` | 只把 Windows 镜像到 WSL；要求 WSL 没有 Windows 没有的修改 |
| `pull` | 只把 WSL 生成物回传 Windows；只在两边 HEAD 相同时允许 |
| `clean-git` | 同步一致后，删除 WSL 独有的本地分支、对齐远端引用与标签、过期 reflog 并 gc |
| `setup --replace-lake` | 首次配置 WSL 副本的 `.lake` 共享缓存链接（已有本地 `.lake` 会移出备份） |

`check` 的日志在 `.verify/build.log`，摘要 JSON 在 `.verify/last.json`；
`web` 的日志在 `.verify/web.log` 和 `.verify/web-build.log`。
`check` 默认只编译目标，不运行隔离验收；完整隔离验收仍用：

```sh
python3 scripts/lean/check_section01_layout.py --group foundations --build
```

隔离验收不再自动改 WSL 副本；需要时显式运行 `workbench.py sync`。

## Git 一致性规则

`sync` / `push` 会要求并保证：

1. WSL 副本切到 Windows 当前分支和同一个 HEAD 提交（必要时从 Windows 仓库本地 fetch）；
2. Windows 中所有已跟踪文件和未跟踪但不被 `.gitignore` 忽略的文件镜像到 WSL；
3. 暂存区 `index` 也从 Windows 复制到 WSL，使 `git status` 的 staged/unstaged 状态一致；
4. 分支的 upstream 配置和远端跟踪引用（如 `origin2/<branch>`）在 WSL 中镜像 Windows；
5. 所有 Git 读取使用 `core.autocrlf=true`，避免 Windows 工作树在 WSL 中被误判为全量修改。

Windows 仓库是源码权威。若 WSL 有 Windows 没有的修改，`push` 会拒绝覆盖，不会静默丢失。
确认 WSL 修改可以丢弃时，用 `sync --force` 或 `push --force`。

`clean-git` 只在两边 HEAD 和工作树一致时执行（可先 `sync`）；它会把 WSL 副本中
Windows 已经删除的本地分支清掉、将其余 refs 对齐到 Windows，并回收不可达的 Git 对象。
这不会改变 Windows 的 Git 数据。

## WSL 生成物回传

只有以下路径被视为 WSL 生成物，允许由 `pull` 回传：

- `blueprint/web/`
- `blueprint/print/`
- `blueprint/src/*.paux`
- `blueprint/lean_decls`（`leanblueprint web` 的声明索引）

`pull` 只在 Windows 与 WSL 的 HEAD 相同时工作，因此旧提交上生成的网页不会被误当成当前结果。
如果 Windows 也改了同一生成物且两边内容不同，会拒绝覆盖；确认后可 `pull --force`。
`blueprint/web/` 目前仍受 Git 跟踪（历史安排），所以回传后 `git status` 会显示这些生成物改动；
是否提交由维护者按仓库约定决定。
