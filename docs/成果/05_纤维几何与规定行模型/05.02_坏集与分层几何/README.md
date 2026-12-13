# 05.02 坏集与分层几何

## 本节成果

- **05.02.01**　先区分每点坏与一致坏，再通过删行证明公共因子与参数无关。Corollary 2 给出消去全部设计参数后的秩检验。
- **05.02.02**　把检验写成行空间 $U$ 的函数。固定 $a=\dim(U\cap T_{\ker})$ 后，相容集与坏集均在层内闭。本条第 4 节给出同层与跨层的边界实例。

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
