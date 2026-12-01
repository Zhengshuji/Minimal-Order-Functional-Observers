# Lean 模块依赖图

> 数学前置关系记在各成果文档的「直接证明依赖」字段与 `docs/研究方向.md` 中；本图只回答"编译需要加载哪些模块"。
> 由 `scripts/lean/check_import_graph.py` 强制；P2 起可由脚本生成邻接表。

## 一、规则（v2）

| 来源 | 允许 import（除 Mathlib 外） |
|---|---|
| 成果文件夹 `Q1/<Branch>/R…` | 本分支任意成果；`Compression` 分支的成果（若本分支的 DEPS 含 Compression，见下） |
| 分支入口 `Q1/<Branch>.lean` | `Q1/<Branch>.Main`、`Q1/<Branch>.ClaimsCheck` |
| 分支 `Main` | 只允许本分支成果的 `Main` |
| `Q1/All.lean` | 各分支入口与 `ClaimsCheck` |

分支 DAG（允许的跨分支 import）：

```
Compression ──► DEC ──► MinOrder
     ├────────► FibreGeometry
     ├────────► Kronecker
     └────────► DirectFind
```

`MinOrder` 与 `Kronecker` 之间**没有边**；任何分支不得 import `All`。

## 二、当前状态（v2 试点）

```
Q1.Compression.R00_01_01_RankIdentity.Auxiliary → Mathlib
Q1.Compression.R00_01_01_RankIdentity.Main → Auxiliary
Q1.Compression.Main → R00_01_01_RankIdentity.Main
Q1.Compression → Q1.Compression.Main, Q1.Compression.ClaimsCheck
Q1.All → Q1.Compression, Q1.Compression.ClaimsCheck
```

其余分支尚未建立（等对应成果迁移时再建，避免空目录）。

## 三、数学图与 Lean 图不一致时

允许，但必须写原因。典型情形：

- `MinOrder` 在数学上使用 `DEC` 的多个结论，Lean 里只 import 它们所在的成果 `Main`——这是设计；
- `Kronecker` 与 `MinOrder` 结论相关但无 import 边——这是硬规则；
- 出现"文档说依赖、代码不 import"时，先改代码或先改规范，不允许长期并存。

## 四、检查

```bash
python scripts/lean/check_import_graph.py --self-test
```

自测会临时制造 `Q1.MinOrder` import `Q1.Kronecker.Main`，要求检查器报错并删除。
