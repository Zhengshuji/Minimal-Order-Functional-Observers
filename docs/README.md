# 成果文档体系

[项目维护入口](../management/README.md) · [工作准则](../management/Guide.md) · [当前实施计划](../management/Plan.md)

以下为旧版资料，章节数量和执行规则只作历史参考。

本目录以 **Section / Subsection / Result** 树整理「最小阶功能观测器」的 45 篇原子成果：
每个 Result 是一个可独立引用、可独立审计的数学结论，配有纸面证明与（部分）Lean 形式化。

## 入口

- [Section 03　参数化与复杂度（含 Fernando 分析与算法改进）](成果/03_参数化与复杂度/README.md)

- **核心成果摘要**：[核心成果摘要.md](核心成果摘要.md)
- 成果索引：[成果/索引.md](成果/索引.md)
- 问题定义：[问题定义及分析.md](问题定义及分析.md)
- 模型与阶数：[问题定义及分析.md](问题定义及分析.md)
- 问题定义及分析：[问题定义及分析.md](问题定义及分析.md)
- 全局定义表（符号表）：[全局定义表.md](全局定义表.md)
- 研究方向（Section 树）：见仓库根 [README.md](../README.md) 的“成果树”一节
- 文献位置：[文献综述.md](文献综述.md)
- Lean 组织规范：[../lean/docs/组织规范.md](../lean/docs/组织规范.md)

## 结构

| Section | 主题 | Subsection 数 | Result 数 |
|---|---|---|---|
| 00 | 原始问题的等价变形与结构刻画 | 3 | 7 |
| 02 | 可行性判定与证书 | 4 | 9 |
| 03 | 参数化与复杂度 | 3 | 6 |
| 04 | 最小阶与构造 | 3 | 5 |
| 05 | 纤维几何与规定行模型 | 3 | 8 |
| 06 | Kronecker 结构约化 | 3 | 9 |

Section01（阶数单调性）已并入 03.01.01，不再单独存在；编号保留 00、02–06 的缺号。

## 组织原则

- **编号 `XX.YY.ZZ`**：XX = Section，YY = Subsection，ZZ = Result；只表达分类归属、不表达数学依赖；
- **树形唯一归属**：每个 Result 只属于一个 Subsection；
- **五节结构**：1 概述 / 2 核心陈述（2.1 设定、2.2 假设与条件、2.3 定义、2.4 引理/断言/注记、2.5 主要成果）/ 3 证明（3.1 纸面 + 3.2 Lean）/ 4 边界 / 5 关系；
- **只有第 5 节可以提及其他成果**；§4 只写本命题自身的限制；
- **证明依赖是 DAG**，只作审计信息，记录在索引与 `lean/docs/results.json`；
- **Lean 不参与成果分类**：Lean 在 `lean/Q1/` 中按同名 Section/Subsection/Result 组织，形式化状态写在各 Result 的 3.2 节与 `TODO_LEAN.md`。

## 检查

```bash
python scripts/check_docs.py
python scripts/check_structure.py
python scripts/lean/check_dependency_closure.py
python scripts/lean/check_mapping.py
python scripts/lean/check_import_graph.py
python scripts/lean/check_no_placeholders.py
```

检查项：链接、编号与目录一致、README 覆盖全部 Result、五节结构、索引/DAG/依赖三向一致、
Lean 模块路径存在、接口声明真实、无 `sorry/admit/axiom`。

- 符号按正文顺序首次定义、其后各篇直接引用：问题数据、模型与阶数约定以 [问题定义及分析.md](问题定义及分析.md) 为准，全局共用记号以 [全局定义表.md](全局定义表.md) 为准；单篇内部的局部记号在该篇定义处就地交代。
