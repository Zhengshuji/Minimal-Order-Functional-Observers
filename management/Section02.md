# Section 02 · Lean 实施方案

[全节数学蓝图](../blueprint/Section02.md) · [当前计划](Plan.md) · [交接规则](Blueprint.md)

## 从数学责任到实现

先运行 `python scripts/lean/check_section02_blueprint.py`。它只比较第 3 节目录、入口与已登记声明。语义验收以[全节推导](../blueprint/Section02.md)为准。以下字母对应蓝图中的数学责任，S 编号只表示实施批次。

| 责任 | 首先冻结的接口 | 可交付的最小验证 |
|---|---|---|
| A → S0 | 核的生成条件、乘积与拼接行等价 | 现有两组 11 项回归，检验空核 |
| B、H → S1 | 满秩因子、坐标对、固定块相容性 | 固定一次坐标后逐频率验证，再用 H 展示改变内逆与改变基的区别 |
| C、D → S2 | 一般线性映射下的商基实现、无约束最大候选 | 空自由块与不相容固定块分别测试，D 不导入最优性 |
| E、F → S3 | 同域最小值、商上算子、实截面 | 复用 Section 01 的 slot.select 与 observer.replace。实数以外先补扩域接口。检验负差值、零空间和无解 |
| G → S4、S5 | 带输出的有理算法与见证映射 | 先验证四个方向的解转换，再附长度、时间证书。最小阶传递只等 E，无需等 F 的紧性证明 |

## 基线与目录

当前核对范围为 14 篇正文的 78 个第 3 节条目，包括定义、断言及说明。现有入口是 Q1.Compression 和 Q1.Projections。保留 11 项公开目标作为回归集。下列其余名称为拟建模块，未创建空文件。文章和代码不要求一一对应。

| 拟建领域 | 持有对象 | 对后续开放的接口 |
|---|---|---|
| LinearAlgebra.RankFactor | 一般域满行、满列、左右逆 | 秩保持、共同右因子、行坐标 |
| LinearAlgebra.RowPair | 已有投影，增加一般映射的像与商基 | 夹逼空间实现、像维数增量、补零 |
| ControlTheory.Observability | 复用 Section 01 滤过 | 不变空间、商上的诱导映射和频移 |
| Observer.Compression | 给定系统和核基的矩阵坐标 | 两种压缩、相容性及同一见证 |
| Observer.FeasibleSpace | 固定行、行对空间和可行性 | 候选 V、存在性、相对维数 |
| Observer.Threshold | 同域最小值、图扩张 | 阈值、谱下界、紧性 |
| Algorithm.Rational | 可计算的消元、选基、求解 | 带输出正确性的九个工具，分离无解分支 |
| Complexity.Rational | 编码、位长、运算计数 | 高度、成本模型、统一多项式 |
| Observer.Recovery | 有理系统结构与候选 | 实例映射、解恢复、条件成本传递 |

一般域工具不得导入观测器。纯矩阵秩式优先接入已有 LinearAlgebra.Compression，涉及 SystemData 后才引入 Observer。旧源码只用于核对类型、提取引理和寻找反例。

## 实施批次

| 批次 | 工作与起点 | 退出条件 |
|---|---|---|
| S0 公共接口 | 对照新库和 Tools 的 RowSpace、RealComplexRank、MinorRank。列出完整类型、假设、已有调用者及可复用结论。核对 compression.distinct 等未决项 | 重用、特化或补证各有理由。两个现有组的目标均保留 |
| S1 坐标 | 先交 column.factor、column.rank 的 Prop 和左右逆来源。复核后扩展至 column.spectral、recover、lift、valid 及 target 系列 | 正反向规格可分开编译，覆盖零秩、无自由行和宽矩阵。不同选择的存在性另审 |
| S2 空间 | 可与 S1 并行设计。首单 pair.realize、pair.feasible。随后补 pair.minimum、support、bounds 和 max 系列 | 空间夹逼与谱条件分离，给出固定行不相容的反例及同域存在性等价 |
| S3 优化 | 先实现 field.extend、field.realize，再接 threshold、tight。提取非零复向量空间的特征值引理 | 无解、零维和整数差值分支齐全。分别检查复域与实域的最优值，禁止未经证明直接互换 |
| S4 有理基础 | 可独立开始 arith.basic、clear、det 的规格。先验证有理输出，再验证 Bareiss 和各工具成本 | 九项工具逐项标出正确性、高度、运行成本。条件界与无条件界分别记账 |
| S5 预处理与恢复 | sys 系列复用 S4。matrix 路径承接 S1，space 路径承接 S2。用 S3 检查最优性 | 四个有理见证转换、补零与精确行数独立通过。时间证书缺失时只报语义归约 |

## 如何落地

1. 负责人先固定共用定义和跨组 ID。建议新增 Coordinates、FeasibleSpaces、Thresholds、RationalTools、Recovery 五组。先登记 Coordinates，后续按实际需要接入。修改 [组配置](../scripts/lean/foundations.py) 前核对现有三组路径和测试。
2. 每组准备独立 Statements、实现 Main、生成的 Audit 三个入口。先将蓝图中已确认的节点写成解析器识别的索引行。未确定量词的条目继续留在数学草案，不能用空声明占位。组间只导入所需接口，禁止用所有章节汇总入口补依赖。
3. 每次交付先对照原文和独立 Prop，写出特化方式、隐藏引理及边界，再开始证明。证明失败时按 Guide 分类。共享库和注册表由负责人统一修改，其他执行者只处理约定目录。
4. 下面以已登记的 projections 组示范。仓库根运行 Python，Lean 命令在 lean 目录运行。草案阶段先只跑前两步。替换组名时同步修改大小写对应的模块名。

~~~sh
python scripts/lean/foundations.py --group projections --specs-only
(cd lean && lake build Q1.Projections.Statements)
python scripts/lean/foundations.py --group projections
python scripts/lean/foundations.py --check
python scripts/lean/test_foundations.py
python3 scripts/lean/check_section01_layout.py --group projections --build
~~~

最后一条在 Linux 或 WSL 中进行独立构建与公理审计。生成索引通过只说明映射存在。每组交接报告须分开列出已编译规格、已证目标、语义差异、未登记目标和外部依赖。全节通过还要求每篇正文的未决事项有明确处置。

## 第一张可分派任务

只处理 S1 的两个首发目标。输入为 [02.02.01 规格](../blueprint/FullColumn.md) 与 compression.factor。交付 X 左逆和 B 右逆的可用来源、两个独立 Prop、两个方向的证明草案和零秩实例。不得把任意满列秩坐标对自动提升为原系统解。负责人复核后再扩展实现。
