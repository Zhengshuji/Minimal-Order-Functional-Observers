# TODO_LEAN：00.02.02 子空间夹逼与可实现性

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/Section00_EquivalentReformulation/Subsection02_Subspaces/00.02.02_子空间夹逼与可实现性.md`。

- 当前状态：**partial**
- 已形式化：7 行；待补：0 行

## 已形式化

- Claim 1（$W_0\subseteq W\subseteq\mathcal T$ 且 $\dim(W/W_0)\le r$） ｜ `Sandwich.lean` / `sandwich` ｜ 已形式化
- Claim 1（$\mathcal T$ 的每个元素都是某个自由行的像） ｜ `Sandwich.lean` / `sandwich`（合取的第 4 分量） ｜ 已形式化
- Claim 2（满足条件的 $W$ 可被某个 $R$ 实现） ｜ `Sandwich.lean` / `sandwich_converse` ｜ 已形式化
- Claim 2（$r=0$ 的边界） ｜ `Sandwich.lean` / `sandwich_converse_zero` ｜ 已形式化
- Main Theorem（两个方向的合取） ｜ `Main.lean` / `sandwich_criterion` ｜ 已形式化
- 辅助：右乘不放大行空间 ｜ `Auxiliary.lean` / `rowSpace_mul_le` ｜ 已形式化
- 辅助：一族行对的原像 ｜ `Auxiliary.lean` / `exists_rows_mul_eq` ｜ 已形式化

## 待补的 Lean 内容

- 3.2 表未列出逐条缺口；见 registry 的 missing 与 §4.2。

## registry 登记的缺口

- 坐标接口（唯一坐标表示）依赖 00.02.01 的补齐

## 已知困难与边界（摘自 §4.2）

- **$r=0$。** Claim 2 的补零行数为零，$t\le r=0$ 迫使 $t=0$，即 $W=W_0$：满足条件的 $W$ 只能是 $W_0$ 本身。
- **$R$ 不唯一。** Claim 2 只保证存在一个 $R$；$R$ 不是不变量，$W$ 才是。
- **只用 $t$ 行。** 结论以商维数 $t$ 计量；其余 $r-t$ 行为零，故"$W$ 可实现"与"$W$ 用 $r$ 行可实现"是同一件事。
- **$W_0=\mathcal T$。** 夹逼区间退化成一个点，Claim 1 与 Claim 2 都只允许 $W=\mathcal T$。
- **只到子空间为止。** 本条按 $t=\dim(W/W_0)$ 计量，不给出固定阶 $q$ 的观测器；阶与补零的关系不在本条的结论内。
- **不判断条件是否成立。** 本条对任何满足 $W_0\subseteq W\subseteq\mathcal T$ 的子空间都成立，不对 $W$ 是否满足观测器的条件作任何断言。

## 验收标准

- `lake build Q1.Section05_FibreGeometry.Main`（或对应 Section 入口）通过；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`check_structure.py`、`check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。
