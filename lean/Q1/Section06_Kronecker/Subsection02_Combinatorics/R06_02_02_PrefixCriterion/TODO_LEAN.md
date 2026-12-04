# TODO_LEAN：06.02.02 前缀判据

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/06_Kronecker结构约化/06.02_组合判据与动态规划/06.02.02_前缀判据.md`。

- 当前状态：**partial**
- 待补：3 行


## 待补的 Lean 内容

- 结论 68 的计数形式（c(e_j)≥j 与 g(e_j)=j ⇒ Σ=D_det） ｜ — ｜ 未迁
- 结论 68 的 c(e_j)/g(e_j)/D_det 计数形式 ｜ — ｜ 未形式化（registry 登记）
- PinnedDP / PinnedMaxLast（DP 与最大末项压缩）未迁 ｜ — ｜ 未形式化（registry 登记）

## registry 登记的缺口

- 结论 68 的 c(e_j)/g(e_j)/D_det 计数形式
- PinnedDP / PinnedMaxLast（DP 与最大末项压缩）未迁

## 已知困难与边界（摘自 §4.1/§4.2）

- 实施边界及验收见下节。

## 验收标准

- `lake build Q1.Section06_Kronecker.Subsection02_Combinatorics.R06_02_02_PrefixCriterion.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 实施顺序

先证乘一次式把 V_(e+1) 送入 V_e，固定点取一个非零一次式。用 hall_iff_prefix_columns 对 Fin j 实例化，重复次数由该次数最后一次出现的前缀核对。证明在 Hall 条件下紧集必为完整前缀。把外积写成饱和行列式线的截面，用次数为零判定处处非零。充分方向固定最长紧前缀，再对全列表调用 06.02.01。输出适配 prefixCheck 的双向等价。

## 目标声明草图

下列签名用于确定接口。辅助谓词及实参按对应模块补齐。

```text
prefix_correct : SortedDegrees es → AllPrefixes (prefixCheck c g d) es ↔ FixedTypeFeasible es
```

先在对应成果 Main 中验收中间声明的假设、量词和输出，再用 #print axioms 检查依赖。条件性声明保留实际未完成的几何或成本接口为显式假设，通过后同步登记正文覆盖表及 results.json。
