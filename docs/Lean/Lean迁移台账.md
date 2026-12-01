# Lean 迁移台账

> 记录"哪条旧声明搬到了哪里、类型与证明有没有变化"。P1/P2 试点只完成 00.01.01。

## 一、字段

| 字段 | 含义 |
|---|---|
| 旧仓库 / commit | 来源（`q1-functional-observer` @ `77dcc30e` 等） |
| 旧文件 / 声明 | 原路径与完全限定名 |
| 新文件夹 / 声明 | `Q1/<Branch>/R…/` 下的路径与新名字 |
| 类型变化 | 无 / 泛化 / 特化 / 等价改写（写理由） |
| 证明变化 | 无 / 改写（写理由） |
| 构建 | NotBuilt / LocalPass / CIPass / Failed |
| 公理 | Pending / Standard / ExtraAxiom |
| 日期 | 迁移日期 |

## 二、阶段进度

| 阶段 | 内容 | 状态 |
|---|---|---|
| P0 | 架构规范 v2（两层结构、成果文件夹、分支 DAG） | 完成 |
| P1 | 空工程与分支入口 | 完成 |
| P2 | 00.01.01 试点 | **完成**（见下） |
| P3 | 00.01.02（多文件成果） | 未开始 |
| P4 | 一个依赖前置成果的 DEC / MinOrder 命题 | 未开始 |
| P5 | 其余成果按分支迁移 | 未开始 |

## 三、已完成：00.01.01

| 项 | 内容 |
|---|---|
| 旧声明 | `Q1Paper.rank_vstack_add_rank_mul`（`Fin` 索引，旧工程 `77dcc30e`） |
| 新文件夹 | `lean/Q1/Compression/R00_01_01_RankIdentity/` |
| 新声明 | `Q1.Compression.RankIdentity.rank_fromRows_eq_rank_add_rank_mul`（主）；`rank_fromRows_add_map`、`finrank_range_prod`、`range_mulVecLin_eq_ker_of_forall`（辅） |
| 类型变化 | 泛化：`Fin m/n/p/r` → 任意 `Fintype`；假设改为 `range N = ker P`（只需张成，不需基） |
| 证明变化 | 重写：复用抽象秩–零化度结构，未复制 `Fin` 版证明 |
| 构建 | LocalPass（`lake build Q1.Compression`、`lake build Q1.All`，1896 jobs） |
| 公理 | Standard（`propext`、`Classical.choice`、`Quot.sound`） |
| 日期 | 2026-12-02 |

## 四、下一步（P3 计划）

| 文档 | 新文件夹（计划） | 说明 |
|---|---|---|
| 00.01.02 压缩判据 | `Q1/Compression/R00_01_02_CompressionCriterion/` | 拆 `Definitions` / `Algebraic` / `Spectral` / `RealComplexBridge` / `Main`，检验"多文件成果"规则 |
| 第一个 DEC 命题 | `Q1/DEC/R01_…` | 检验"分支串联 + 跨分支 import"规则 |
| 第一个 MinOrder 命题 | `Q1/MinOrder/R02_…` | 只 import `Compression` 与 `DEC` 的成果，验证 DAG |

## 五、禁止事项

- 边迁移边改证明（先原样搬，编译通过后再规范）；
- 迁移后保留两个可编辑副本；
- 用 `axiom`/`sorry` 填补缺口；
- 在台账里写"已迁移"但没有构建记录。
