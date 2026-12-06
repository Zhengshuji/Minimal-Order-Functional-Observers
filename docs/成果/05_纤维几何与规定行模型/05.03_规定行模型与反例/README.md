# 05.03 规定行模型与反例

## 本节成果

- **05.03.01 规定行纤维。** 固定 $L_0$ 后，纤维是 $r=q-r_0$ 个 $T_{\ker}\cap U$ 的陪集之积，维数为 $r\,a$；在 $V_0\in U^{r_0}$ 下给出非空判据 $UZ_S\subseteq U+T_{\ker}$。
- **05.03.02 规定行谱因子。** 规定行纤维每点都坏时，在 $\dim\mathcal B_0<r$ 的条件下一致坏：存在与 $Y$ 无关的 $\lambda_0$，且 $g\in\mathbb C[\lambda]$。
- **05.03.03 反例与边界实例。** 五个显式例子：可行薄纤维、坏点非内点、$\omega+\tau-k<s$ 不排除可行、$Z_S\ne0$ 的可行薄层，以及坏集在 $\mathrm{Gr}(\omega,k)$ 上不闭。

## 接口

| Result | Lean 模块 | 主要声明 |
|---|---|---|
| 05.03.01 | `lean/Q1/Section05_FibreGeometry/Subsection03_FixedRows/R05_03_01_FixedRowFibre/Main.lean` | `fixedRowFibre`、`mem_fixedRowFibre`、`fixedRowFibre_nonempty_iff`、`fixedRowFibre_eq_coset`、`fixedRowDir`、`finrank_fixedRowDir` |
| 05.03.02 | `lean/Q1/Section05_FibreGeometry/Subsection03_FixedRows/R05_03_02_FixedRows/Main.lean` | 规定行谱因子的 Lean 声明 |
| 05.03.03 | `lean/Q1/Section05_FibreGeometry/Subsection03_FixedRows/R05_03_03_Examples/Main.lean` | 五个边界实例的 Lean 声明 |

- 05.03.01 的纤维、非空判据与维数已形式化。
- 05.03.02 的谱因子主定理仍为部分形式化。
- 05.03.03 的实例部分形式化。

- Subsection Tools：暂无
- Lean 入口：`lean/Q1/Section05_FibreGeometry/Subsection03_FixedRows/Main.lean`

## 依赖

- **05.03.01**：依赖 05.01.01 的全自由纤维。
- **05.03.02**：依赖 05.03.01 的规定行纤维与 05.02.01 的固定谱因子。
- **05.03.03**：依赖 05.01.01/05.01.02 的纤维与 gcd 判据。
