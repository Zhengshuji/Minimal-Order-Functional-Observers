# Minimal-Order Functional Observers

本仓库以原子化方式重新整理「最小阶功能观测器 / q1」的数学成果：每篇文档对应一个可独立引用的核心结果，编号 `XX.YY.ZZ`（研究方向 / 依赖层级 / 同层顺序）。

## 入口

- 成果索引（方向表、全部成果、依赖 DAG、来源索引、反向索引、历史映射）：[docs/成果/索引.md](docs/成果/索引.md)
- 文档体系说明：[docs/README.md](docs/README.md)
- 问题与记号：[docs/项目研究的问题描述.md](docs/项目研究的问题描述.md)
- 文献位置：[docs/文献综述.md](docs/文献综述.md)

## 范围

- 纳入：Paper I（判定理论）、Paper II（最小阶）、Paper V（纤维结构）、Kronecker 路线。
- 不纳入：direct_Find、multiplication_gate；Paper III/IV 不在本次成果树内。
- 本阶段只做文档与数学审查，不迁移、不重构 Lean；Lean 只作为已有成果的验证依据登记。

## 检查

```bash
python scripts/check_docs.py
```
