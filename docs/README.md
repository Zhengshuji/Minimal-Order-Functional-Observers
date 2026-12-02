# 成果文档体系

本目录以**原子化 + 逻辑分支**方式整理「最小阶功能观测器 / q1」的数学成果：`成果/` 下每条逻辑分支一个目录，目录内一篇文件对应一个可独立引用的核心结果；`docs/` 顶层的几份文档是共同约定。

## 入口

- 成果索引（方向/子类、按分支排列的全部成果、证明依赖 DAG、论文来源、后续应用、相关成果、历史映射、开放问题）：[成果/索引.md](成果/索引.md)
- 问题定义：[问题定义.md](问题定义.md)
- 模型与阶数约定：[模型与阶数约定.md](模型与阶数约定.md)
- 假设登记：[假设登记.md](假设登记.md)
- 统一符号表：[统一符号表.md](统一符号表.md)
- 研究方向：[研究方向.md](研究方向.md)
- 文献位置：[文献综述.md](文献综述.md)
- Lean 使用说明：[Lean/README.md](../lean/docs/README.md)

## 逻辑分支

| 分支 | 目录 | 内容 |
|---|---|---|
| Section00 | `成果/Section00_EquivalentReformulation/` | 压缩、子空间与结构界 |
| Section01 | `成果/Section01_OrderProperties/` | 阶数单调性 |
| Section02 | `成果/Section02_FeasibilityCertificates/` | 判定条件、证书、有理数据与位长 |
| Section03 | `成果/Section03_ParametricComplexity/` | 规模界、固定阶与参数化复杂度 |
| Section04 | `成果/Section04_MinimalOrder/` | 最小阶定理、谱下界、二分与构造 |
| Section05 | `成果/Section05_FibreGeometry/` | 纤维、坏集与闭性、固定行与反例 |
| Section06 | `成果/Section06_Kronecker/` | 结构约化、选列与 DP、行槽与复杂度 |

## 组织原则

- **一个文件一个核心成果**：定理、判据、构造、算法、反例。证明中的辅助引理原则上留在主成果文件；只有具备独立假设、独立证明与独立用途时才单独成文。
- **编号 `XX.YY.ZZ`**：XX = Section，YY = Subsection，ZZ = Result；编号只表达分类归属、不表达数学依赖，每个 Result 树形唯一归属。
- **依赖层级 L 单独计算**：L=0 表示无项目内证明依赖，否则 L=1+max(直接证明依赖的 L)；它只出现在第 1 节与索引，不进入文件名。
- **五种关系分开登记**：证明依赖（`直接证明依赖`）、后续应用（由反向依赖生成）、模型关系（`所属模型` + `相关成果`）、论文来源（`来源论文位置`）、替代路线（`相关成果`，如 Paper II 与 Kronecker）。
- **Lean 不参与成果分类**：成果文件不按 Lean 组织；Lean 在 `lean/` 中按同名逻辑分支组织，形式化状态记在对应成果文档的第 7 节，使用说明见 [Lean/README.md](../lean/docs/README.md)。

## 证明状态

- 数学状态：`proved` / `conditional` / `candidate` / `conjecture` / `refuted` / `open`。
- 证据类型：完整纸面证明、引用标准定理、外部算法后端、精确计算、有限采样。实例验证不等于定理证明。
- 候选结论（如 Kronecker 行槽位复杂度）在标题与第 1 节直接标 `candidate`，不靠附注补救。

## 版本基准

| 仓库 | 分支/commit | 用途 |
|---|---|---|
| `q1-functional-observer` | `main` @ `77dcc30e` | Paper I / II / V、旧 Lean 工程、验证脚本 |
| `q1-test-temp` | `main` @ `a2b058f3` | Kronecker 主线、PINNED 文档、Lean 模块、验证脚本 |

## 检查

```bash
python scripts/check_docs.py
```

检查：链接与锚点、五条分支目录（`成果/索引.md` + 每分支平铺成果文件，不允许更深层级）、唯一编号、八节顺序与标题、元数据字段、**文件元数据 / 索引表格 / Mermaid 三向一致**、L 与依赖一致、状态枚举、仓库内路径存在。CI 在每次 push/PR 上运行。
