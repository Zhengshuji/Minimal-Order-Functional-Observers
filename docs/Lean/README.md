# Lean 工程说明

Lean 工程在 `lean/`，按 Section / Subsection / Result 组织，与 `docs/成果/` 一一对应。

## 入口

- 全库入口：`Q1.All`（汇总 Tools 与 Section00–06 的 `Main`）
- 各 Section 入口：`lean/Q1/SectionXX_*/Main.lean`
- 各 Subsection 入口：`lean/Q1/SectionXX_*/SubsectionYY_*/Main.lean`
- Result 入口：`RXX_YY_ZZ_*/Main.lean`

## 构建与检查

```bash
cd lean && export PATH=$HOME/.elan/bin:$PATH && lake build Q1.All

python scripts/check_docs.py
python scripts/lean/check_dependency_closure.py
python scripts/lean/check_mapping.py
python scripts/lean/check_no_placeholders.py
python scripts/check_structure.py
python scripts/lean/check_import_graph.py
```

## 规范与历史

- 组织规范：[组织规范.md](组织规范.md)
- 历史编号映射：[历史编号映射.md](历史编号映射.md)
- 依赖与覆盖审计（自动生成）：[DEPENDENCY_AUDIT.md](DEPENDENCY_AUDIT.md)

## 历史审计记录

`docs/Lean/审计/<编号>.md` 是迁移期保留的历史审计快照（原 §7–§9 内容），
后续将把其中有价值的信息合并进对应 Result 文档的 3.2 节。
