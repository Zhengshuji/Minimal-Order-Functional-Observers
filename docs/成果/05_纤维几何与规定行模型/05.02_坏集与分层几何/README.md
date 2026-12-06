# 05.02 坏集与分层几何

## 本节成果

- **05.02.01 坏集的代数刻画与固定谱因子。**
  - 点坏等价于函数域上全部 $\omega$ 阶子式的 gcd 次数为正。
  - 一致坏等价于有限族系数多项式 $\{q_{\mu,\nu}\}$ 有公共根。
  - 当 $q>\omega$ 且纤维方向对所有行共通时，点坏等价于一致坏，且公共谱因子属于 $\mathbb C[\lambda]$。
- **05.02.02 分层闭性与不可行刻画。**
  - 在每个 $a=\dim(U\cap T_{\ker})$ 为常数的层上，坏集闭，可行集相对开。
  - 某层没有可行点，当且仅当该层的相容集被坏集包含。
  - 另给列消失、列相关两类不可行的充分条件。

## 接口

| Result | Lean 模块 | 主要声明 |
|---|---|---|
| 05.02.01 | `lean/Q1/Section05_FibreGeometry/Subsection02_BadSets/R05_02_01_BadSetAlgebra/Main.lean` | 每点坏、系数判据与固定谱因子的 Lean 声明 |
| 05.02.02 | `lean/Q1/Section05_FibreGeometry/Subsection02_BadSets/R05_02_02_StratifiedClosure/Main.lean` | 层上闭性与不可行框架的 Lean 声明 |

- 05.02.01 的每点坏框架已建立，主定理待证。
- 05.02.02 的不可行框架已建立，主定理待证。

- Subsection Tools：暂无
- Lean 入口：`lean/Q1/Section05_FibreGeometry/Subsection02_BadSets/Main.lean`

## 依赖

- **05.02.01**：依赖 05.01.01 的纤维参数化与 05.01.02 的 gcd 判据。
- **05.02.02**：依赖 05.02.01 的“坏 = 一致坏”。
