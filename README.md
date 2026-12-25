# Minimal-Order Functional Observers

[项目维护入口](management/README.md) · [工作准则](management/Guide.md) · [当前实施计划](management/Plan.md) · [Windows ↔ WSL 工作台](management/Workbench.md)

本地 Lean 验证、Windows/WSL 双向同步和蓝图网页生成统一使用：

```sh
python scripts/lean/workbench.py status
python scripts/lean/workbench.py check
python scripts/lean/workbench.py web
```


## 新理论库

Section 01 使用 LeanArchitect v4.38.0-rc2。[陈述与证明依赖](generated/foundations.graph.md) · [隔离验收和蓝图导出](management/Foundations.md)。默认 Lake 目标是根模块 `Q1`，它汇总当前 Section 01/02 的公开入口；生成的 Lean API 文档也以 `Q1:docs` 为目标。后续章节的链接供迁移时查阅。

[Section 01 阅读指南](generated/foundations.md) · [数学蓝图](blueprint-my/Foundations.md) · [独立构建与迁移计划](management/Foundations.md)

规格入口为 [Q1.Foundations.Statements](Q1/Foundations/Statements.lean)，证明入口为 [Q1.Foundations.Main](Q1/Foundations/Main.lean)。

- 02.01.01 压缩判据：[蓝图](blueprint-my/Compression.md) · [阅读指南](generated/section02.md#result-02-01-01) · [规格入口](Q1/Compression/Statements.lean) · [证明入口](Q1/Compression/Main.lean)
- 02.01.02 子空间表示与投影条件：[蓝图](blueprint-my/Projections.md) · [阅读指南](generated/section02.md#result-02-01-02) · [规格入口](Q1/Projections/Statements.lean) · [证明入口](Q1/Projections/Main.lean)
- 02.02.01 全列秩矩阵束压缩：[蓝图](blueprint-my/FullColumn.md) · [阅读指南](generated/section02.md#result-02-02-01) · [规格入口](Q1/Observer/Compression/Statements.lean) · [证明入口](Q1/Observer/Compression/Main.lean)
- 02.02.02 目标空间坐标化压缩：[蓝图](blueprint-my/Geometry.md) · [阅读指南](generated/section02.md#result-02-02-02) · [规格入口](Q1/Observer/Compression/Statements.lean) · [证明入口](Q1/Observer/Compression/Main.lean)

后面的旧成果树仅供迁移时参考。

## 历史结构（不再执行）

本仓库整理**最小阶功能观测器**的数学成果：45 篇 Result 按 **Section / Subsection / Result** 树组织，
编号 `XX.YY.ZZ` = Section / Subsection / Result。

## 入口

- **核心成果摘要（先读这个）**：[docs/核心成果摘要.md](docs/核心成果摘要.md)
- 成果索引（Section 总览、全部 Result、证明依赖 DAG）：[docs/成果/索引.md](docs/成果/索引.md)
- 文档体系说明：[docs/README.md](docs/README.md)
- 问题定义及分析：[docs/成果/archieve/问题定义及分析.md](docs/成果/archieve/问题定义及分析.md)
- 全局定义表（符号表）：[docs/成果/archieve/全局定义表.md](docs/成果/archieve/全局定义表.md)
- 文献综述：[docs/文献综述.md](docs/文献综述.md)
- Lean 组织规范：[lean-docs/组织规范.md](lean-docs/组织规范.md)

## 成果树（研究方向）

当前 45 篇成果按 Section / Subsection / Result 组织：

| Section | 主题 | Result 数 |
|---|---|---|
| 00 | 原始问题的等价变形与结构刻画 | 7 |
| 02 | 可行性判定与证书 | 9 |
| 03 | 参数化与复杂度 | 6 |
| 04 | 最小阶与构造 | 5 |
| 05 | 纤维几何与规定行模型 | 8 |
| 06 | Kronecker 结构约化 | 9 |

> Section01（阶数单调性）已并入 03.01.01；编号保留 00、02–06 的缺号。

### Subsection

| 编号 | 名称 | 所属 Section | Result 数 |
|---|---|---|---|
| 00.01 | 压缩空间与秩恒等式 | 00 | 2 |
| 00.02 | 子空间与可实现性 | 00 | 2 |
| 00.03 | 投影与结构界 | 00 | 3 |
| 02.01 | 线性约束消元与秩一致性 | 02 | 1 |
| 02.02 | 谱条件的有限形式 | 02 | 3 |
| 02.03 | 证书与精确判定 | 02 | 3 |
| 02.04 | 有理数据与位长 | 02 | 2 |
| 03.01 | 规模界 | 03 | 3 |
| 03.02 | 固定阶多项式判定 | 03 | 1 |
| 03.03 | 参数化与存在论 | 03 | 2 |
| 04.01 | 最小阶定理 | 04 | 1 |
| 04.02 | 谱下界与紧性 | 04 | 2 |
| 04.03 | 判定接口与构造 | 04 | 2 |
| 05.01 | 纤维结构与谱判据 | 05 | 3 |
| 05.02 | 坏集与分层几何 | 05 | 2 |
| 05.03 | 规定行模型与反例 | 05 | 3 |
| 06.01 | 几何约化 | 06 | 2 |
| 06.02 | 组合判据与动态规划 | 06 | 3 |
| 06.03 | 行槽模型与复杂度 | 06 | 4 |

### 说明

- 编号 `XX.YY.ZZ` 只表达分类归属，不表达数学依赖；每个 Result 树形唯一归属。
- 研究方向不代表假设集合；每条成果的假设见其第 2 节（[问题定义及分析](docs/成果/archieve/问题定义及分析.md) 登记模型与阶数约定）。
- Lean 侧同名 Section/Subsection（`Q1/SectionXX_*/SubsectionYY_*/`）与这里一一对应。
- 例：`05.02.01` 表示 Section05 的 Subsection02 的第 1 个 Result。

## 算法实现（本地，暂不入库）

`algorithm/` 是与成果树一一对应的参考实现与算例，目前**只在本地维护、未纳入版本库**（已写入 `.gitignore`）。
其内容与 `docs/成果` 的 Section / Subsection 对应，待稳定后再单独入库。

## 构建与检查

Lean 工程在 WSL 中构建，Windows 侧的源码与文档经 `workbench.py` 同步到 WSL 副本：

```sh
python scripts/lean/workbench.py check                 # 默认 lake build Q1
python scripts/lean/workbench.py check --only Q1/Observer/Compression/Statements.lean
python scripts/lean/workbench.py check --target Q1.Audit.Section02
python scripts/lean/workbench.py sync                  # Windows → WSL，并回传 WSL 蓝图生成物
python scripts/lean/workbench.py web                   # lake build :blueprint + leanblueprint web
```

完整的 Section 隔离验收仍在 WSL 中运行：

```sh
python3 scripts/lean/check_section01_layout.py --group foundations --build
```

工作台保证 Windows 与 WSL 副本处于同一分支、同一 HEAD，并同步工作树、暂存区和 WSL 蓝图生成物；
详细规则见 [management/Workbench.md](management/Workbench.md)。旧版 `tools/verify.py` / `tools/verify.sh` / `tools/verify.cmd`
只是 `workbench.py check` 的兼容入口。

## 说明

- 数学内容以各 Result 文档为准；Lean 覆盖见其 3.2 节，未完成部分见对应 Lean 文件夹的 `TODO_LEAN.md`。
- 降级为研究记录的内容在 `docs/研究记录/`（本地草稿，已写入 `.gitignore`，不入库、不进入成果索引、不作为可引用成果）。
