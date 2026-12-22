# Section 01 · 基础理论的维护与验收

[Lean 模块导读](../lean/Q1/Foundations/README.md) · [通用控制理论规格](../lean/Q1/ControlTheory/Observability/Statements.lean)

先读[八个主题的数学蓝图](../blueprint/Foundations.md)，再用[命题与证明对照表](../generated/foundations.md)定位源码。只关心代码时，可分别从[规格](../lean/Q1/Foundations/Statements.lean)、[实现](../lean/Q1/Foundations/Main.lean)、[审计](../lean/Q1/Audit/Foundations.lean)进入。

## 本轮验收

Lean 4.35.0 在全新临时工程中依次通过规格、证明与审计三个目标。入口闭包共 77 个 Lean 源文件，独立规格占 23 个模块，61 个公开目标的类型与公理核对通过。无旧章节目录参与。另有 4 项框架测试通过，覆盖反向依赖、规格夹带证明、仅有命题的草稿及两层导入分离。仍有 linter 警告。该记录只对应本轮快照，变更后按下方命令重验。

## 这次迁移如何划界

八篇文章保留原阅读顺序。一篇可以包含多个结论，一个主题可在蓝图里分多行，纯定义文章 01.02.01 不计证明数量。原有 48 个公开目标加上以下 13 个补充目标，组成当前验收集合。辅助引理由主定理传递依赖检查，未把每条局部引理都列为独立成果。

| 文档 | 新目标 | 如何复核 |
|---|---|---|
| 01.01.01 | 滤过稳定与右乘不变性 | 在一般域上独立检查，无需 SystemData 或可行性假设 |
| 01.01.01 | 固定行满秩时的可行行数 | 用满秩等式消去固定行数，不宣称该行数最小 |
| 01.02.02、01.03.03 | 两个带输出的构造规格 | some 同时保存行数与相应维度的实矩阵。none 要求最优值为顶且排除所有合法输出 |
| 01.02.03 | 整数窗口 | 先判空再转自然数，检查无解等价、最小性和调用次数。正文已有非负下界，负上界才是容易遗漏的情形 |
| 01.03.01 | 全自由模型最小值 | 同时检查 qMin 和满行秩模型的 MINDEC，空矩阵提供零见证 |
| 01.03.02 | 六个跨维度归约 | 每个方向在维度依赖和上构造一个 PolyModelReduction。实例映射用复制、删除或恒等机器，解映射用恒等机器 |

输入位成本另增 CostModel，把四个函数作为参数。schoolbookScale 保留旧尺度。参数本身不证明某种整数算法的渐近复杂度。模型提升保留较弱假设的原定理，使用时可特化到文中的满秩实例。输出规格证明存在满足关系的答案，没有提供实数输入上的可执行选择器。有理层机器证书针对项目的编码和受限实例族，不扩大到任意实数编码。

## 新模块的依赖规则

[行空间右作用](../lean/Q1/LinearAlgebra/RowSpace/Actions.lean)只用通用矩阵理论。[可观测空间](../lean/Q1/ControlTheory/Observability/Definitions.lean)只接收任意域上的 A 和 C。[滤过与不变性](../lean/Q1/ControlTheory/Observability/Invariance.lean)再引入右作用。实矩阵系统、固定行和两条秩条件在 Observer 层组合。今后需要不变性的证明可直接导入控制理论，无需导入整个观测器模型。

通用层不得反向导入 Observer、Algorithm 或 Foundations，线性代数层不得依赖控制理论。规格层仅引入 Definitions、Statements、Interfaces 和已复用的公共库。实现层不能导入 Audit。公共库仍包含旧 Tools 的若干文件，迁出时按数学对象逐项替换。

### 接入下一组成果

1. 先写一条可独立复核的数学规格。蓝图格式为 `- @稳定ID Lean全名 前置ID或短横线 §定位 说明`。关键前置 ID 用逗号分隔，依赖排在使用者之前。多个 Result 可以引用同一 ID，声明只登记一次。
2. 将 `abbrev 名称_statement : Prop := ...` 放进领域 Statements。加入规格聚合入口并运行 `python scripts/lean/foundations.py --specs-only` 和 `lake build Q1.Foundations.Statements`。这一阶段不读取证明模块，也不要求先有同名定理。
3. 冻结假设与输出后另写定理。若用到更一般的结果，增加一个同名适配定理给出特化过程。证明文件接入实现入口。类型审计由脚本生成，禁止直接修改生成文件。
4. 新的独立成果组应另建聚合入口与蓝图，按需求导入已有主题。复用现有脚本的闭包与分层检查。当前脚本的生成目标仍专用于 Foundations，第二批再抽取多组配置。

## 哪些文件应当修改

| 变更 | 修改位置 | 必查事项 |
|---|---|---|
| 章节调整 | docs 及蓝图定位 | 稳定 ID 不变，领域模块不随章节移动 |
| 定理改变 | 先改独立声明和蓝图，再改证明 | 逐项比较对象、底域、量词、维度、前提和输出 |
| 只换证明 | Proofs 或 Internal | 保持原规格，重跑类型和公理检查 |
| 隐含数学事实 | 先在蓝图说明用途，再选领域 | 记录使用的外部定理和实例化条件，不能以文献引文代替 Lean 证明 |
| 成本、构造或模型扩展 | 独立接口 | 分开登记存在性、输出关系、可执行性、运行界 |

目前保留旧路径的 import 转发文件，仓库中的直接调用者改用领域命名空间。只保留 import 路径不等于保留旧全限定名称，外部代码需更新 open 和显式前缀。旧 results.json、Section01 语义复核和试点记录用于历史对照。基础库仍复用 Tools 中的线性代数与机器理论，独立构建不要求迁完所有公共数学库。

## 重现与导出

在仓库根运行。前两条重新生成，第三条只检查同步性。

~~~sh
python scripts/blueprint.py
python scripts/lean/foundations.py
python scripts/lean/check_section01_layout.py
python scripts/lean/test_foundations.py
python scripts/lean/export_foundations.py ./Section01-export
~~~

导出目录须尚不存在。导出文件来自审计入口的本地 import 闭包，默认 Lake 目标是审计模块。源码更改后重新导出，不在副本上维护第二套证明。

在已配置 Lean 的 Linux 或 WSL 中，从仓库根运行完整检查。

~~~sh
python3 scripts/lean/check_section01_layout.py --build
~~~

工具只共享外部 Lake packages，临时目录没有仓库的 Q1 编译缓存。先构建规格，再构建实现，最后将每个定理赋给独立 Prop，逐项检查公理报告是否齐全。只允许 propext、Classical.choice、Quot.sound 的子集。若希望单独核查数学含义，仍需对照正文与独立声明。通过类型检查只能说明实现满足已写下的规格。

## 下一批的准入条件

1. 先取 02.01.01 验证跨章复用。把公共行块的秩恒等式留在线性代数层，把两条压缩等价式留在观测器层。新增目标前先比对已有 RowSpace 与 RealComplexRank 的声明类型。
2. 维护两个方向的映射。对一个规格有多种实现的情况，保留稳定数学 ID，用独立适配定理组合已有证明。补齐通用节点的 Mathlib 来源与人工依赖，避免将文件 import 图称作证明依赖图。
3. 旧的全仓文档检查器依赖早期模板和目录规则。按章节切换到可识别稳定锚点、规格入口和纯定义条目的检查，再替换旧 CI。未经整仓核对，不删除其他章节的门禁。
4. 历史路径的转发文件不属于新工程。后续迁移以新模块的依赖、规格和独立验收为准，无需为维持旧目录形状增加代码。
