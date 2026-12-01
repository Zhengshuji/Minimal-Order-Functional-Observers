# Lean 架构规范（P0，冻结）

> 状态：**冻结**。本文件是 Lean 工程的唯一架构依据；修改需单独提案，不随新论文或新分支随意变更。
> 数学组织依据是 `docs/` 的 37 篇成果文档，不是论文编号；论文只是这些成果的来源之一。

## 一、六条原则

1. **数学成果优先于论文。** Lean 的组织单位是"成果文档 + 命题"，不是 Paper I/II/V 各建一套。
2. **公共数学基础只有一个来源。** 秩、行空间、商空间、核空间只实现一次，放在 `Q1.Core`。
3. **研究模型必须显式分离。** 行槽（原始 q1）、行满秩、输出独立是三个模型，各有自己的定义与规格，不共用一个模糊的 `DEC`。
4. **证明、算法、复杂度分层。** 存在性证明、可执行算法、复杂度上界是三件事，分别登记。
5. **正式成果与研究尝试分离。** `Research/`、`Examples/`、scratch 不进入正式定理入口，也不进入正式审计。
6. **每条正式命题可追溯。** 成果文档编号 → Lean 模块 → 声明 → 依赖文件，四者可双向查询。

## 二、顶层目录

```
lean/                         唯一 Lean 源码位置（Lake 直接在此构建）
  lean-toolchain
  lakefile.toml               多个 lean_lib target，一个 Mathlib pin
  lake-manifest.json
  Q1/
    Core/                     公共数学基础（长期稳定）
    Models/                   问题模型层
    B00_Common/               00 分支
    B01_PaperI/               01 分支
    B02_PaperII/              02 分支
    B03_PaperV/               03 分支
    B04_Kronecker/            04 分支
    Research/                 研究实验（不进入正式入口）
    Examples/                 实例验证
    All.lean                  全项目集成入口（可选，不是默认构建）
docs/Lean/                    架构规范、映射表、模块依赖图、状态表、迁移台账
scripts/lean/                 构建、import 检查、声明检查、公理审计、清单生成
audit/                        现有审计产物；`audit/lean/` 在 P2 起存放构建与公理报告
```

`.lake/` 为构建产物，不提交。

## 三、Core：公共数学基础

```
Q1/Core/
  LinearAlgebra/{Basic,RankIdentity,RankAdditivity}.lean
  Matrices/{Rank,MatrixLinearMap}.lean
  RowSpaces/{Basic,Algebraic}.lean
  Subspaces/{Projection,Quotient,Dimension}.lean
  Polynomials/{GCD,RootCriteria}.lean
  FiniteDimensional/Basis.lean
```

准入规则（全部满足才可放入 Core）：

- 一般数学命题，不含论文专属概念（不出现 `DEC`、`W_0`、`H_A` 这类项目对象）；
- 不依赖任何分支；
- 优先抽象线性映射/子空间形式，矩阵形式作为接口；
- 被至少两个独立分支使用，或有独立数学意义。

反例： $\operatorname{rank}[LA;L;CA;C]=\operatorname{rank}[L;CA;C]\iff\operatorname{row}H_A\subseteq\operatorname{row}H$ 是**成果**，属于 `B00`，不属于 Core。
正例： $\dim\operatorname{im}(f,g)=\dim\operatorname{im}f+\dim g(\ker f)$ 属于 Core。

**晋升流程**：分支内先用 → 出现第二个独立使用者 → 提案 → 迁入 Core 并在两处保留兼容别名一段时间 → 删除分支内副本。禁止"先删后修"。

## 四、Models：问题模型层

```
Q1/Models/
  BaseData.lean               (A, C, L0, 实数输入、复化约定)
  RowSlot/{Definitions,Specification}.lean
  FullRowRank/{Definitions,Specification}.lean
  OutputIndependent/{Definitions,Specification}.lean
```

| 模型 | 约定 | 阶数范围 |
|---|---|---|
| `RowSlot` | 原始 q1；`L=[L0;R]`，允许行线性相关 | `r0 ≤ q ≤ n` |
| `FullRowRank` | 额外 `rank L = q` | 需要两侧提升约束 |
| `OutputIndependent` | 再要求 `rank[C;L] = p + q` | 上端改为 `κ − p` |

规则：

- 模型层只定义问题与规格，**不证明**分支主定理；
- 不同模型之间的转换定理必须显式命名（如 `rowSlot_of_fullRowRank`），不得默认成立；
- 实数输入与复化谱参数分开命名（`DEC` 只用于同域辅助模型时，必须在名字上标明，例如 `DEC_sameField`）；
- Paper V 的"规定行/全自由"两个模型放在 `B03_PaperV` 自己的 `Models/` 子目录，**不**并入 `Q1/Models`——它们不是原始 q1 的模型。

## 五、五个分支：编号与路径严格对应

映射规则：成果文档 `BB.LL.DD` → 模块 `Q1.<Branch>.L<LL>.D<DD>_<Name>`。

| 分支 | 目录 | 对应文档 |
|---|---|---|
| 00 | `Q1/B00_Common/` | 00.01.01–00.02.02 |
| 01 | `Q1/B01_PaperI/` | 01.01.01–01.04.01 |
| 02 | `Q1/B02_PaperII/` | 02.01.01–02.03.01 |
| 03 | `Q1/B03_PaperV/` | 03.01.01–03.03.02 |
| 04 | `Q1/B04_Kronecker/` | 04.01.01–04.03.02 |

示例：`00.01.01` → `Q1/B00_Common/L01/D01_Compression/`；`04.02.02` → `Q1/B04_Kronecker/L02/D02_DynamicProgramming/`。

**命题族** = 同分支、同层级的全部 `Dxx`。每个 `Dxx` 是一个独立可构建的单元。

每个分支另有四个入口：`MainTheorems.lean`、`API.lean`、`ClaimsCheck.lean`、`Audit.lean`（见第七节）。

## 六、成果文档内部如何拆文件

按数学职责拆，不按引理数量拆。每个 `Dxx` 至少两个文件：

```
D01_Compression/
  Definitions.lean          该成果用到的对象与记号（不重复 Core 的定义）
  <MathFunction>.lean       一个数学功能一个文件（如 RankIdentityBridge、KernelBasis、
                            AlgebraicCompression、SpectralCompression、RealComplexBridge）
  Main.lean                 该成果的正式结论入口（必须存在）
```

`sorry` 不得出现在任何 `Dxx` 的正式文件里。

## 七、入口文件与四层入口

| 层次 | 文件 | 职责 |
|---|---|---|
| 单篇成果 | `Dxx/Main.lean` | 该文档的正式结论，其他文件不得绕过它对外 |
| 分支正式链 | `Bxx/MainTheorems.lean` | 导入该分支所有 `Dxx/Main` |
| 最小公共接口 | `Bxx/API.lean` | 只导出其他分支允许使用的声明（`export`/`#check` 清单可核） |
| 声明星明 | `Bxx/ClaimsCheck.lean` | 每个已登记命题一条 `#check` |
| 公理审计 | `Bxx/Audit.lean` | 每个正式声明一条 `#print axioms` |
| 全项目 | `All.lean` | 导入五个分支的 `MainTheorems`；仅集成时构建 |

**B02 使用 B01 的成果时只允许 import `B01_PaperI/API.lean`**，不得 import B01 内部文件。

## 八、import 规则（由脚本强制）

| 来源 | 允许 import（除 Mathlib 外） |
|---|---|
| `Q1.Core` | `Q1.Core` |
| `Q1.Models` | `Q1.Core`、`Q1.Models` |
| `B00` | `Q1.Core`、`Q1.Models`、`Q1.B00_Common`（内部的非 API 也允许） |
| `B01` | `Q1.Core`、`Q1.Models`、`Q1.B00_Common.API`、`Q1.B01_PaperI` |
| `B02` | `Q1.Core`、`Q1.Models`、`Q1.B00_Common.API`、`Q1.B01_PaperI.API`、`Q1.B02_PaperII` |
| `B03` | `Q1.Core`、`Q1.Models`、`Q1.B00_Common.API`、`Q1.B03_PaperV` |
| `B04` | `Q1.Core`、`Q1.Models`、`Q1.B00_Common.API`、`Q1.B04_Kronecker` |
| `Research` | 上述任一正式模块 + `Q1.Research` |
| `Examples` | 正式模块 |

硬规则：

- **B02 与 B04 之间没有证明依赖**（两条路线都研究最小阶，但结论不可互换）；
- **B03 不依赖 B01 的算法证明**（只允许 B00 API）；
- 任何分支不得 import `Research`；
- `All` 只允许 import 五个 `MainTheorems`。

## 九、两张图

| 图 | 回答的问题 | 维护方式 |
|---|---|---|
| 数学依赖图（`docs/数学依赖图.md`） | 证明这个成果在数学上需要哪些前置成果 | 人工审查 + 文档 |
| Lean import 图（`docs/Lean/Lean模块依赖图.md`） | 编译这个模块需要加载哪些 Lean 模块 | `scripts/lean/check_import_graph.py` 生成 |

两图**不必一致**：B02 数学上使用 Paper I 的多个结论，但只导入 `B01_PaperI.API` 暴露的少数声明。出现不一致时，必须在模块依赖图里写明原因。

## 十、正式与研究代码的边界

| 区域 | 进入 MainTheorems | 进入正式审计 | 允许 sorry |
|---|---|---|---|
| Core / Models | 是 | 是 | 否 |
| 已完成 `Dxx` | 是 | 是 | 否 |
| 条件性正式定理 | 是，名字与文档标明条件 | 是 | 否 |
| 部分完成成果 | 否 | 仅已完成部分 | 否（未完成部分不进正式树） |
| `Research/` | 否 | 独立研究审计 | 允许，但必须在 `FORMALIZATION_GAPS` 登记 |
| `Examples/` | 否 | 实例验证 | 否 |

一个文件里有若干已完成引理与一个未完成主定理时：引理进正式模块，主定理留在 `Research/`，登记表标 `Partial`。

## 十一、命题的多维状态

`docs/Lean/形式化状态表.md` 每条命题一行，六个维度：

| 维度 | 取值 |
|---|---|
| 数学状态 | Proved / Complete / Candidate / Open / Refuted |
| Lean 覆盖 | None / Partial / Exact / Generalization / Conditional |
| 构建状态 | NotBuilt / LocalPass / CIPass / Failed |
| 公理审计 | Pending / Standard / ExtraAxiom |
| 计算属性 | PropOnly / Noncomputable / Decidable / Executable |
| 复杂度覆盖 | None / Arithmetic / OutputBound / BitComplexity |

示例（01.03.01）：`Proved | Conditional | CIPass | Standard | Noncomputable | Partial`。

**禁止**用 `complete/partial/none` 一个词概括。

## 十二、Lake 工程与构建目标

一个 package、一个 `lean-toolchain`、一个 `lake-manifest.json`、一个 Mathlib pin（沿用 `v4.35.0`）。

| Target | 内容 |
|---|---|
| `Q1Core` | `Q1.Core` |
| `Q1Models` | `Q1.Models` |
| `Q1B00` | `Q1.B00_Common` |
| `Q1B01` | `Q1.B01_PaperI` |
| `Q1B02` | `Q1.B02_PaperII` |
| `Q1B03` | `Q1.B03_PaperV` |
| `Q1B04` | `Q1.B04_Kronecker` |
| `Q1Research` | `Q1.Research` |
| `Q1Examples` | `Q1.Examples` |
| `Q1All` | `Q1.All` |

默认构建只有 `Q1Core`、`Q1Models`；CI 分别构建五个分支与 `Q1All`；`Q1Research` 单独构建、不阻塞正式链。

**唯一源码位置**：`lean/`。禁止 WSL 另存一套正式源码，禁止 `build.sh` 复制源码后再构建。

## 十三、CI 检查（每个 PR）

| 检查 | 工具 | 失败含义 |
|---|---|---|
| 分支构建 | `lake build Q1Core Q1Models Q1B00 …` | 证明不能编译 |
| import 规则 | `scripts/lean/check_import_graph.py` | 跨分支越界依赖 |
| Claims 存在性 | `scripts/lean/check_claims.py` | 登记的声明不存在 |
| 公理审计 | `scripts/lean/check_axioms.py` | 出现 `sorryAx` 或额外公理 |
| 重复声明 | `scripts/lean/check_duplicates.py` | 同名/同型声明 |
| 清单刷新 | `scripts/lean/generate_inventory.py` | 索引与源码不一致 |

公理允许集：`propext`、`Classical.choice`、`Quot.sound`。

## 十四、冻结决策

| 项 | 决定 |
|---|---|
| 工程数 | 1 |
| 源码 | `lean/` |
| 命名空间 | `Q1`（分支内 `Q1.B01_PaperI` 等） |
| 编号映射 | 与 Markdown 的 `分支.层级.文档` 完全一致 |
| 跨分支复用 | 只经 `API.lean` |
| 正式入口 | `MainTheorems.lean`；单篇 `Main.lean` |
| 未完成 | `Research/` + 缺口登记 |
| 构建 | Lake 多 target，单一 Mathlib pin |
| 检查 | CI 强制执行 |

## 十五、P1 验收标准（本轮）

1. `lean/` 能在干净环境中 `lake build Q1Core`、`Q1Models`、`Q1B00`–`Q1B04` 分别通过；
2. `check_import_graph.py` 对空工程 0 违规，且能抓到一个故意构造的违规（自测）；
3. CI 跑通；
4. 不含任何 `sorry`/`axiom`；`All.lean` 不参与默认构建。

通过后才进入 P2（00.01.01 试点迁移）。
