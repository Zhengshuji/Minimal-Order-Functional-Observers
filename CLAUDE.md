# CLAUDE.md — 项目规范（Minimal-Order-Functional-Observers）

> 本文件是本仓库的**唯一开发规范**。开始工作前先读本文件与 `README.md`、`docs/Lean/组织规范.md`。
> 更细的 Lean 架构说明以 `docs/Lean/组织规范.md` 为准；本文件记录日常必须遵守的约定。

## 1. 项目定位

本仓库以**原子成果**方式整理「最小阶功能观测器 / q1」的数学结果：每个 Result 是一个可独立引用、
可独立审计的数学结论，配有纸面证明与（部分）Lean 形式化。

- 数学文档：`docs/成果/`
- Lean 工程：`lean/Q1/`
- Lean 工程管理（状态、审计、迁移）：`docs/Lean/`
- 自动检查：`scripts/`

## 2. 编号与归属

- 编号 `XX.YY.ZZ` = **Section / Subsection / Result**：
  - `XX`：阶段性研究进展（对应论文章节）；
  - `YY`：该阶段中的一个研究方面（对应小节）；
  - `ZZ`：原子成果序号。
- 编号只表达**分类归属**，不表达数学依赖；不随证明结构变化。
- 成果归属是**树**：每个 Result 只有一个归属；数学证明依赖是 **DAG**，只作审计信息。
- **不设委托关系**：每个 Result 自己完整负责其定义、Claims、证明与边界；其他成果需要时直接引用其正式声明。
- 公共工具放 `Tools/`（`lean/Q1/Tools/` 或 Section/Subsection 级 `Tools/`），Tools 不占编号、不依赖具体 Result。

## 3. 成果文档规范（`docs/成果/.../XX.YY.ZZ_名称.md`）

固定五节：

```text
1. 证明状态（> 引用块：纸面证明状态 + Lean 验证状态）
2. 核心陈述
   2.1 设定与记号
   2.2 假设
   2.3 Definitions
   2.4 Claims
   2.5 Main Theorem
3. 证明
   3.1 纸面证明（按 Claims / Main Theorem 顺序）
   3.2 Lean 形式化验证（表格：数学内容 | Lean 声明 | 状态）
4. 边界
   4.1 特殊情形与边界
   4.2 适用范围与限制（只写本成果自身的限制）
5. 关系
   5.1 前驱关系（表格 + 链接）
   5.2 后继关系（表格 + 链接）
```

规则：

- 核心陈述只写数学；不写历史、证明思路、Lean 状态、后续计划、文件位置；
- 每个 Claim 自带完整假设与结论；不设"推论"节；
- **只有第 5 节可以提及其他成果**；§4 只讲本命题自身的限制；
- 3.2 表中逐条列出已形式化与未形式化项；未形式化项写"本条缺口，见 4.2"，不得写成委托；
- 文档状态必须与 Lean 实际覆盖一致：不得因为存在同名声明就宣称完整，必须核对假设、量词、域与结论。

## 4. Lean 组织规范

```text
lean/Q1/
├── All.lean                 # 汇总全部入口
├── Tools/                   # 全项目公共工具（不依赖具体 Result）
├── SectionXX_名称/
│   ├── Main.lean            # 汇总本 Section 的 Subsection
│   ├── Tools/
│   └── SubsectionYY_名称/
│       ├── Main.lean        # 汇总本 Subsection 的 Result
│       ├── Tools/
│       └── RXX_YY_ZZ_名称/  # Result 文件夹
│           ├── Main.lean    # 正式接口入口
│           ├── Definitions.lean
│           └── ...
```

- Section 与 Subsection 同构，只区别下级节点类型；
- `Main.lean` 只做汇总与接口暴露，不重复定义/证明；外部默认通过 Result 的 `Main` 使用成果；
- 不建空文件、纯 import 文件、无意义包装；
- 一个数学结论只有一个权威定义；
- namespace 与目录一致：`Q1.SectionXX_….SubsectionYY_….ResultName`；
- 公共工具按最低公共祖先放置；Tools 不得 import 具体 Result，不得循环 import。

## 5. 状态、审计与一致性

| 文件 | 作用 |
|---|---|
| `docs/成果/索引.md` | 全部成果、L、依赖、来源 |
| `docs/Lean/results.json` | 每成果的 `status`、`requires`、`claims`、`missing`、`notes` |
| `docs/Lean/迁移台账.md` | 文档 → Lean 文件夹 → 主要声明 → 状态 |
| `docs/Lean/审计/<编号>.md` | 声明对照、假设/量词、公理、依赖、缺口 |
| `docs/Lean/DEPENDENCY_AUDIT.md` | 由脚本生成的依赖与覆盖总表 |

规则：

- `status` 只有 `complete` / `partial`；`partial` 必须列 `missing`；`complete` 不得有 `missing`；
- `complete` 不得依赖 `partial`（依赖闭包检查强制）；
- 文档、Lean、`results.json`、台账、审计五者必须一致；改一处要同步其余；
- `missing` 只记真正的数学缺口，不记"旧文件未迁"。

## 6. 自动化检查与构建

在仓库根目录：

```bash
python scripts/check_docs.py
python scripts/lean/check_dependency_closure.py
python scripts/lean/check_mapping.py
python scripts/lean/check_no_placeholders.py
python scripts/lean/check_import_graph.py
python scripts/lean/check_import_graph.py --self-test
```

Lean 构建（WSL）：

```bash
cd lean && export PATH=$HOME/.elan/bin:$PATH && lake build Q1.All
```

- 公理检查：核心声明只允许 `propext`、`Classical.choice`、`Quot.sound`；
- 不允许 `sorry` / `admit` / 显式 `axiom`；
- CI：`.github/workflows/` 的 docs 与 lean 两个 workflow 必须都通过。

## 7. 工作约定

- 仓库在 WSL：`~/WorkSpace/lean4/Minimal-Order-Functional-Observers`；Windows 侧只读访问用 UNC。
  **已存在的 WSL 文件不能通过 UNC 覆盖**（会报 `GetFileSecurityW EIO`），改文件用 WSL 内 Python 脚本。
- 分支：`personal` 跟踪 `origin/restructure/atomic-results`；推送用
  `git push origin personal:restructure/atomic-results`，不要新建 `personal` 远端分支。
- 提交信息用中文：`<类型>：<一句话>`（类型如 命题 / 整理 / 修复 / 规范 / 迁移）。
- 提交前跑全部检查；小步提交，不把多天工作堆成一个提交。
- 不提交 `lean/lake-manifest.json` 的构建改动；不改他人未提交的改动。
- `docs/Lean/results.json` 是 **LF** 行尾，改动时保持 LF，避免整文件 churn。
- 新增成果优先加入已有 Section/Subsection，不轻易改外层结构。

## 8. 迁移现状（2026-12）

全项目 Section/Subsection 目标结构与 53 篇成果的旧→新编号映射见
`docs/Lean/Section_MAP.md`；迁移按该表逐 Subsection 进行。


- `Section00_EquivalentReformulation` 已按新架构落地（6 个 Result、Section/Subsection Main、Tools/RowSpace、Tools/Complexification）；
- 其余成果仍暂留旧分支目录（`DEC/`、`MinOrder/`、`FibreGeometry/`、`Kronecker/`、`Foundations/`），
  待按 Section 01–06 迁移；迁移完成后再删除分支目录与旧检查逻辑；
- `00.01.03 阶数单调性` 待迁入 Section 01；
- 00.03.01/00.03.02 的实数据、复谱版本（复化桥接）尚未形式化，已在 `results.json` 标为 partial。
