# Minimal-Order Functional Observers

本仓库整理「最小阶功能观测器 / q1」的数学成果：41 篇 Result 按 **Section / Subsection / Result** 树组织，
编号 `XX.YY.ZZ` = Section / Subsection / Result。

## 入口

- 成果索引（Section 总览、全部 Result、证明依赖 DAG）：[docs/成果/索引.md](docs/成果/索引.md)
- 文档体系说明：[docs/README.md](docs/README.md)
- 问题定义：[docs/问题定义.md](docs/问题定义.md)
- 模型与阶数：[docs/模型与阶数约定.md](docs/模型与阶数约定.md)
- 假设登记：[docs/假设登记.md](docs/假设登记.md)
- 统一符号表：[docs/统一符号表.md](docs/统一符号表.md)
- 文献位置：[docs/文献综述.md](docs/文献综述.md)
- Lean 组织规范：[lean/docs/组织规范.md](lean/docs/组织规范.md)

## 算法实现

- 总览：[algorithm/README.md](algorithm/README.md)
- 算法与成果对照：[algorithm/ALGORITHMS.md](algorithm/ALGORITHMS.md)
- 统一算例：[algorithm/examples/systems/](algorithm/examples/systems/)

目录与 `docs/成果` 的 Section / Subsection 一一对应；在仓库根目录运行：

```bash
python -m algorithm.Section06_Kronecker.main --self-test
python -m algorithm.Section06_Kronecker.main --example
python -m algorithm.Section06_Kronecker.main algorithm/examples/systems/fernando_2026b.json --mode row-slots
```

Paper I 的固定阶、FPT、零自由行模块分别位于
`algorithm/Section02_...` 与 `algorithm/Section03_...`，可直接按模块运行。

## 构建

Lean 工程在 WSL，使用 mathlib：

```bash
cd lean && export PATH=$HOME/.elan/bin:$PATH && lake build Q1.All
```

## 检查

```bash
python scripts/check_docs.py
python scripts/check_structure.py
python scripts/lean/check_dependency_closure.py
python scripts/lean/check_mapping.py
python scripts/lean/check_import_graph.py
python scripts/lean/check_no_placeholders.py
```

## 说明

- 数学内容以各 Result 文档为准；Lean 覆盖见其 3.2 节，未完成部分见对应 Lean 文件夹的 `TODO_LEAN.md`。
- 降级为研究记录的内容在 `docs/研究记录/`，不进入成果索引，不作为可引用成果。
