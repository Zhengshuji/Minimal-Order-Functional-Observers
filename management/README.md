# 项目维护入口

[Section 02 全节蓝图](../blueprint-my/Section02.md) · [Lean 实施批次与验收](Section02.md)

[蓝图编写与分工](Blueprint.md) · [Windows ↔ WSL Lean 工作台](Workbench.md) · [下一组规格草案](../blueprint-my/FullColumn.md)

项目处于既有理论的规范化与形式化阶段。新增工作以仓库内的 `Q1/` 为准。旧章节源码只提供定义、证明和反例线索。遇到冲突时，先记录数学差异，再决定是否复用。无须为沿用旧路径建立新兼容层。

## 从哪里开始

| 目的 | 阅读顺序 |
|---|---|
| 接手一次任务 | [实施计划和当前批次](Plan.md) → [操作与行为准则](Guide.md) |
| 核对一条结论 | [数学蓝图](../blueprint-my/Foundations.md) → [命题和证明对照](../generated/foundations.md) → 正文 |
| 扩展 Lean | [领域模块导读](../Q1/Foundations/README.md) → [依赖规则与验收命令](Foundations.md) |
| 处理新主题 | [02.01.01 压缩判据蓝图](../blueprint-my/Compression.md) → [02.01.02 投影条件蓝图](../blueprint-my/Projections.md) |

## 维护责任

- Result 以问题为单位，一篇可以陈述多个核心结论。正文保留动机、完整数学论证和适用范围。
- 蓝图以稳定数学 ID 为单位。文件按主题分组，节点允许跨文章复用。锚点负责定位，章节号不进入公开命名空间。
- Lean 按数学领域分层。独立 Prop 固定验收目标，证明负责提供该类型的项，审计检查两者和公理依赖。
- `generated/` 只存派生视图。进度以[计划](Plan.md)的证据和实际构建为准。脚本能证明的事项与人工语义复核分开记录。
- `management/` 下这些文件是人工维护的记录与说明，不由脚本覆盖；真正自动生成的是 `generated/`（由 `scripts/lean/foundations.py` 生成）、`blueprint/lean_decls`（LeanArchitect 导出）、`blueprint/web`（leanblueprint 网页）。Lean API 文档站点由 GitHub Actions 在部署时生成，不把整站的 HTML 提交进本仓库。
- 仓库内只有一套受维护的 Lean 源码。Lean 工程与 Git 同根，`lakefile.toml`、`lean-toolchain` 和 `Q1/` 均在仓库根目录，正常工作直接在仓库根目录构建。干净验收临时隔离本地依赖，结束后清理临时目录，无需导出工程或压缩包。

本文负责入口与职责，Guide 管工作规则，Plan 管顺序和当前状态，Foundations 管已落地的检查与限制。新规范从所有新建或迁移的内容开始执行。旧的目录镜像、原子 Result、手工完成表、固定分支、整章阻塞等要求均已停用。旧版历史可从提交 a66a917 追溯。
