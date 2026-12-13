# 05.03 规定行模型与反例

## 本节成果

- **05.03.01**　固定规定行的两个压缩坐标，检验纤维非空性，并求出维数 $ra$。
- **05.03.02**　先逐谱点检验补秩，再处理临界时的移动谱点。Corollary 1 给出固定 $U$ 的最少自由行数，Corollary 2 把优化缩至最小维层。

05.03.02 第 4 节用移动谱点说明临界时为什么可能还要加一行。全自由模型的边界实例见 05.01.02、05.02.02。

## 接口

| Result | Lean 模块 | 主要声明 |
|---|---|---|
| 05.03.01 | `lean/Q1/Section05_FibreGeometry/Subsection03_FixedRows/R05_03_01_FixedRowFibre/Main.lean` | `fixedRowFibre`、`mem_fixedRowFibre`、`fixedRowFibre_nonempty_iff`、`fixedRowFibre_eq_coset`、`fixedRowDir`、`finrank_fixedRowDir` |
| 05.03.02 | `lean/Q1/Section05_FibreGeometry/Subsection03_FixedRows/R05_03_02_FixedRows/Main.lean` | 规定行谱因子的 Lean 声明 |

- 05.03.01 的纤维、非空判据与维数已形式化。
- 05.03.02 的谱因子主定理仍为部分形式化。

- Subsection Tools：暂无
- Lean 入口：`lean/Q1/Section05_FibreGeometry/Subsection03_FixedRows/Main.lean`

## 依赖

- **05.03.01**：依赖 05.01.01 的全自由纤维。
- **05.03.02**：依赖 05.03.01 的规定行纤维与 05.02.01 的固定谱因子。
