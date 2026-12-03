# TODO_LEAN：00.02.02 子空间夹逼与可实现性

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/00_原始问题的等价变形/00.02_子空间与可实现性/00.02.02_子空间夹逼与可实现性.md`。

- 当前状态：**partial**
- 已形式化：7 行；待补：1 行

## 已形式化

- Claim 1（$W_0\subseteq W\subseteq\mathcal T$ 且 $\dim(W/W_0)\le r$） ｜ `Sandwich.lean` / `sandwich` ｜ 已形式化
- Claim 1（$\mathcal T$ 的每个元素都是某个自由行的像） ｜ `Sandwich.lean` / `sandwich`（合取的第 4 分量）` ｜ 已形式化
- Claim 2（满足条件的 $W$ 可被某个 $R$ 实现） ｜ `Sandwich.lean` / `sandwich_converse` ｜ 已形式化
- Claim 2（$r=0$ 的边界） ｜ `Sandwich.lean` / `sandwich_converse_zero` ｜ 已形式化
- Main Theorem（两个方向的合取） ｜ `Main.lean` / `sandwich_criterion` ｜ 已形式化
- 辅助：右乘不放大行空间 ｜ `Auxiliary.lean` / `rowSpace_mul_le` ｜ 已形式化
- 辅助：一族行对的原像 ｜ `Auxiliary.lean` / `exists_rows_mul_eq` ｜ 已形式化

## 待补的 Lean 内容

- 坐标接口（唯一坐标表示）依赖 00.02.01 的补齐 ｜ — ｜ 未形式化（registry 登记）

## registry 登记的缺口

- 坐标接口（唯一坐标表示）依赖 00.02.01 的补齐

## 已知困难与边界（摘自 §4.1/§4.2）

- **只到子空间为止。** 本条按 $t=\dim(W/W_0)$ 计量，不给出固定阶 $q$ 的观测器；阶与补零的关系不在本条的结论内。
- **不判断条件是否成立。** 本条对任何满足 $W_0\subseteq W\subseteq\mathcal T$ 的子空间都成立，不对 $W$ 是否满足观测器的条件作任何断言。
- **行数不足时不实现。** Claim 2 要求 $t\le r$；$t>r$ 时本条不给出实现。
- **域。** 按 $K=\mathbb R$ 陈述；证明只用行空间、秩与商空间维数，对任意域成立。

## 验收标准

- `lake build Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.R00_02_02_Sandwich.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 从已有声明接续

从 sandwich_converse 的见证选 W/W₀ 的基，逐向量通过商映射提升回 W。拼接规定行与提升后的自由行，分别用 span 的两个包含关系验证恰得 W。需要唯一坐标时使用 00.02.01 的同一组基。
