# Minimal-Order Functional Observers

本仓库整理「最小阶功能观测器 / q1」的数学成果：40 篇 Result 按 **Section / Subsection / Result** 树组织，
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

## Python 算法

- 总览：[python/README.md](python/README.md)
- 算法与成果对应：[python/ALGORITHMS.md](python/ALGORITHMS.md)
- 统一算例：[python/examples/systems/](python/examples/systems/)

```bash
export PYTHONPATH=python
python -m paper_i.zero_free_rows.solver --demo
python -m paper_i.fixed_order.solver --demo
python -m paper_i.parameterized.solver
python python/kronecker/solver.py --self-test
python python/kronecker/solver.py --example
```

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
