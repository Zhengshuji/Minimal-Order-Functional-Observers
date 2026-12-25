# Section 01 · 基础理论的维护与验收

[Lean 模块导读](../Q1/Foundations/README.md) · [通用控制理论规格](../Q1/ControlTheory/Observability/Statements.lean) · [Windows ↔ WSL 工作台](Workbench.md)

先读[全节数学蓝图](../blueprint-my/Foundations.md)，再用[命题与证明对照表](../generated/foundations.md)定位源码。只关心代码时，可分别从[规格](../Q1/Foundations/Statements.lean)、[实现](../Q1/Foundations/Main.lean)、[审计](../Q1/Audit/Foundations.lean)进入。

## 当前构建边界

Lean、Mathlib 和 LeanArchitect 锁定为 v4.38.0-rc2。默认 Lake 目标是根模块 `Q1`（汇总当前公开入口）；Section 01 的单独实现入口仍是 `Q1.Foundations.Main`。Lake 库只枚举新理论模块与 Section 01 审计。隔离验收从三个入口逐步复制源码，规格阶段只放入 23 个规格模块，全部阶段共 78 个文件。不需要原项目的编译产物、转发模块、Q1.Tools、旧章节或归档。

**API 文档目标修正。** `docgen-action` 从 `lakefile.toml` 的 `defaultTargets` 推导 API 文档 facet；此前默认目标只有 `Q1.Foundations.Main`，因此线上 API 索引只覆盖 Section 01，指向 `Q1.Observer.Compression.*` 等 Section 02 声明的 `docs/find/#doc/...` 链接会跳到 `docs/404.html`。现在默认目标设为根模块 `Q1`，并让 `Q1.lean` 导入全部非审计公开入口，使 `Q1:docs` 覆盖 Section 01/02；`scripts/check_api_docs.py` 在 docs 工作流中防止回归。线上网站还需在提交并推送后由部署工作流重新生成才能生效。

**2026-12-25 工具链升级。** 从 v4.35.0 升至 `leanprover/lean4:v4.38.0-rc2`，Mathlib 升至 `v4.38.0-rc2`（rev `3b556f815b813d7d43e156c4ffc2c07abb413ce0`，与 cslib-frontier 当前 pin 相同），LeanArchitect 升至 `v4.38.0-rc2`。为适配 Mathlib 新 API，修复了 `RowCore.Basic`、`Compression/Internal/RankIdentity`、`Compression/Internal/Criterion`、`Compression/Proofs/Stack`、`PivotFactorization`、`RowPair/Structure`、`Observer/Model/Proofs/ComplexKernel`、`Observer/Compression/Proofs/Coordinates`、`ControlTheory/Observability/Maximal` 的 rank / finrank / 子式界相关证明。升级后完整 `lake build Q1` 为 0 error、0 sorry（仍有 295 条 linter warning），`foundations.py --check` 通过，Section 01 `check_web` 通过，Section 02 仍只有原先 14 个未实现节点；蓝图网页可重新生成。

[行空间基础](../Q1/LinearAlgebra/RowCore/Definitions.lean)与[复杂度接口](../Q1/Complexity/Machine/Definitions.lean)分开定义和证明。可观测扩充直接在固定行空间的商空间中从可观测矩阵选行。选行同时服务于已有见证的压缩，两处均保留全部固定行。

## 蓝图与原文

九篇成果的第 3 节按原文编号定位。每个公开定义或定理在声明处写 LeanArchitect 注解，稳定标签与 Lean 全名分开。标题中的文章号和段号指向原成果，陈述保留量词、底域和边界，定理另写证明思路。定义没有证明完成状态。当前有 72 个 Definition、1 个 Algorithm 和 63 个带证明节点。标签会成为 LaTeX 文件名，因此即使忽略大小写也必须唯一。例如整数总位长用 def.bitsInt，最大位长用 def.maxBitsInt。[逐项阅读](../generated/foundations.md) · [推断依赖](../generated/foundations.graph.md)

实际例子见[行槽结构](../Q1/Observer/RowSlots/Definitions.lean)与[整数窗口证明](../Q1/Foundations/Bridges.lean)。结构字段涉及的数学依赖可以用 uses 补入，其余由 LeanArchitect 解析。proofUses 只在需要补充数学引用时使用。无讨论编号时省略 discussion，已验收节点不设 notReady。原生 JSON 记录标注配置，实际依赖由 Node.inferUses 分别计算。公开定理还要赋给独立 Prop 并核对传递公理。

## 数学责任

本轮保留原有 61 个目标，追加两个独立规格。R1 将已证明的行空间替换纳入类型与公理审计。R3 用[任意域上的选行定理](../Q1/LinearAlgebra/RowSpace/Selection.lean)和[实系统的可行性转移](../Q1/Observer/Optimization/Selection.lean)取代原来借助夹逼判据构造任意替代行的证明。下游的最小阶等价与模型归约继续使用满秩特例，接口保持不变。

核对 R3 时检查三个条件。下标是单射，长度是总秩减固定块秩，原固定块全部保留。固定行相关时，这个结论不能推出总行数等于阶。具体选行是存在性证明，不提供可执行算法。

**切换 LeanArchitect 前的记录。** 在 5651040 基础上加入 observer.replace 与 slot.select 后，Lean 4.35.0 全新临时工程通过规格、实现与审计。规格闭包 23 个模块，隔离源集 80 个文件，63 个目标逐项通过类型与公理核对。仍有 linter 警告。8 项脚本测试通过。

## 历史验收 a66a917

Lean 4.35.0 在全新临时工程中依次通过规格、证明与审计三个目标。入口闭包共 77 个 Lean 源文件，独立规格占 23 个模块，61 个公开目标的类型与公理核对通过。无旧章节目录参与。另有 4 项框架测试通过，覆盖反向依赖、规格夹带证明、仅有命题的草稿及两层导入分离。仍有 linter 警告。该记录只对应本轮快照，变更后按下方命令重验。

## 原有 61 个目标如何划界

九篇文章保留原阅读顺序。一篇可以包含多个结论，一个主题可在蓝图里分多行，纯定义文章 01.02.01 不计证明数量。原有 48 个公开目标加上以下 13 个补充目标，组成当时的验收集合。辅助引理由主定理传递依赖检查，未把每条局部引理都列为独立成果。

| 文档 | 新目标 | 如何复核 |
|---|---|---|
| 01.01.01 | 滤过稳定与右乘不变性 | 在一般域上独立检查，无需 SystemData 或可行性假设 |
| 01.01.01 | 固定行满秩时的可行行数 | 用满秩等式消去固定行数，不宣称该行数最小 |
| 01.02.02、01.03.03 | 两个带输出的构造规格 | some 同时保存行数与相应维度的实矩阵。none 要求最优值为顶且排除所有合法输出 |
| 01.02.04 | 整数窗口 | 先判空再转自然数，检查无解等价、最小性和调用次数。正文已有非负下界，负上界才是容易遗漏的情形 |
| 01.03.01 | 全自由模型最小值 | 同时检查 qMin 和满行秩模型的 MINDEC，空矩阵提供零见证 |
| 01.03.02 | 六个跨维度归约 | 每个方向在维度依赖和上构造一个 PolyModelReduction。实例映射用复制、删除或恒等机器，解映射用恒等机器 |

输入位成本另增 CostModel，把四个函数作为参数。schoolbookScale 保留旧尺度。参数本身不证明某种整数算法的渐近复杂度。模型提升保留较弱假设的原定理，使用时可特化到文中的满秩实例。输出规格证明存在满足关系的答案，没有提供实数输入上的可执行选择器。有理层机器证书针对项目的编码和受限实例族，不扩大到任意实数编码。

## 新模块的依赖规则

[行空间右作用](../Q1/LinearAlgebra/RowSpace/Actions.lean)只用通用矩阵理论。[可观测空间](../Q1/ControlTheory/Observability/Definitions.lean)只接收任意域上的 A 和 C。[滤过与不变性](../Q1/ControlTheory/Observability/Invariance.lean)再引入右作用。实矩阵系统、固定行和两条秩条件在 Observer 层组合。今后需要不变性的证明可直接导入控制理论，无需导入整个观测器模型。

通用层不得反向导入 Observer、Algorithm 或 Foundations，线性代数层不得依赖控制理论。规格层仅引入 Definitions、Statements、Interfaces 和已复用的公共库。实现层不能导入 Audit。本组拒绝旧路径和占位证明。

## 接入下一组成果

1. 先确定数学责任和独立 Prop，登记组入口并在 lakefile.toml 中加入所需模块。给 GROUP_CONFIGS 的新组设置 `"architect": True`。规格阶段允许尚未实现证明。
2. 在公开声明上写 `@[blueprint "稳定标签" ...]`。项目的快速导航约定一个领域命名空间、独立一行开始的注解、形如 `02.01.01 §3.1 标题` 的 title 和显式 statement。定理同时提供 proof 及同命名空间的同名 _statement 规格。模块内部技术引理无需全部成为节点。
3. 运行生成命令，检查源码定位和独立规格。新增章节可以复用导出器、类型配对、隔离构建和图检查。原文段落的组织与复核规则单独维护。尚未迁移的组仍使用自己的索引。
4. 对照原文与 Lean 再复核一次。自动检查能验证段号存在、类型匹配、引用完整性与公理集合，无法判断自然语言和形式命题是否语义等价。

## 在仓库根目录验收

~~~sh
python3 scripts/lean/foundations.py --group foundations --specs-only
python3 scripts/lean/foundations.py --group foundations --check
python3 scripts/lean/test_foundations.py ArchitectChecks
python3 scripts/lean/check_section01_layout.py --group foundations --build
~~~

修改注解或声明后，去掉第二条命令的 --check 更新阅读页和审计。证明依赖变化时，在最后一条命令加 --write-graph 更新依赖页，复核差异后按原命令重验。公理白名单为 propext、Classical.choice、Quot.sound。隔离构建目录会自动清理。

隔离验收只负责验证和审计，不再自动修改 WSL 副本。Windows 与 WSL 的同步、共享缓存、快速 `lake build` 和 `leanblueprint web` 统一由 [Workbench](Workbench.md) 管理：`python scripts/lean/workbench.py sync` 对齐分支/HEAD/工作树/暂存区并镜像源码，`check` 在共享缓存中快速验证，`web` 生成网页并把生成物回传 Windows；旧 `tools/verify.py` / `tools/verify.sh` 只是 `check` 的兼容入口。

## 保留本地导出文件

在仓库根目录（Lean 工程与 Git 同根）运行以下命令。第一行只构建规格，第二行构建实现。第三行调用 LeanArchitect 的原生导出函数，在一个环境中处理全部导入模块，避免多进程重复加载 Mathlib。

~~~sh
lake build Q1.Foundations.Statements
lake build
lake env lean --run scripts/lean/ExportBlueprint.lean Q1.Foundations.Main
~~~

文件写入 `.lake/build/blueprint/`。library 目录含模块索引，module 目录含原生 JSON、LaTeX 和节点片段，Q1.Foundations.Main.graph.json 另含推断出的两类依赖。LaTeX 是供蓝图工程引用的片段，中文排版需相应的字体和宏包。也可用标准 Lake 目标 `lake build Q1:blueprintJson` 与 `lake build Q1:blueprint` 分别导出整个库。


导出后在仓库根目录执行 `python3 scripts/blueprint.py --native --check`，核对原生 JSON、LaTeX 片段、节点标签和生成的依赖页。这个命令读取上次构建的结果。完整的隔离验收会重新编译并重新导出。专题阅读页由同一生成器按成果编号和段号筛选，无需再维护单独的依赖表。

网页蓝图用 `python scripts/lean/workbench.py web` 生成：它先在 WSL 副本里运行 `lake build :blueprint`（生成 `blueprint/src/content.tex` 所引用的 `.lake/build/blueprint/library/Q1.tex`），再运行 `leanblueprint web`，最后把 `blueprint/web`、`blueprint/print` 和 `blueprint/src/*.paux` 回传 Windows。WSL 没有 TeX 时，`blueprint/src/plastex.cfg` 通过 `scripts/lean/kpsewhich` 提供文件查找，`leanblueprint web` 仍可工作；PDF 版本需要 TeX 环境，日常网页生成不需要。GitHub Actions 的 `Deploy Lean Docs and Blueprint` 在推送到 `codex/blueprint-observable-extension` 或 `master` 时执行 `:blueprint` 构建，并由 docgen-action 生成 `/docs` API 文档和 `/blueprint` 网页，部署到 GitHub Pages；蓝图中的 Lean 链接指向 `/docs/find/` 的源代码文档。`lakefile.toml` 的 `checkdecls` 依赖与根模块 `Q1.lean` 供该工作流的 `lake exe checkdecls` 检查使用。
