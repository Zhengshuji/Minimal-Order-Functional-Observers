# 03.03 参数化与存在论

## 本节成果

- **03.03.01 固定参数判定与 FPT 上界。** 以 $\ell=\operatorname{rank}(AN)\le k$ 为参数（不依赖 $r$ 与 $q$），
  $$
  \mathrm{DEC}^{\mathrm{slot}}(r_0+r)
  \ \text{可在}\
  \exp\bigl(O(\ell^2\log(\ell+2))\bigr)\operatorname{poly}(\mathcal L)
  $$
  位操作内判定。结论条件于 Renegar 型实代数判定后端；$r=0$ 时退化为 $\operatorname{poly}(\mathcal L)$。
- **03.03.02 存在论实数归属与判定时间界。** 有界行槽判定 $\mathrm{DEC}^{\mathrm{slot}}\in\exists\mathbb R$，阈值问题 $\mathrm{MINDEC}^{\mathrm{slot}}(Q)\in\exists\mathbb R$；判定时间满足
  $$
  T\le
  \begin{cases}
  \operatorname{poly}(\mathcal L), & r=0,\\
  \min\{\mathcal L^{O(q^2)},\ \exp(O(\ell^2\log(\ell+2)))\operatorname{poly}(\mathcal L)\}, & r\ge1.
  \end{cases}
  $$

## 接口

| Result | Lean 模块 | 主要声明 |
|---|---|---|
| 03.03.01 | `lean/Q1/Section03_ParametricComplexity/Subsection03_Parametric/R03_03_01_Parametric/Main.lean` | `ChartIndex`、`ChartIndex.t_le_m`、`ChartIndex.t_le_r`、`ChartIndex.t_le_two_ell`、`ChartIndex.rank_pos`、`ChartIndex.rank_le_ell` |
| 03.03.02 | `lean/Q1/Section03_ParametricComplexity/Subsection03_Parametric/R03_03_02_Parametric/Main.lean` | 归约公式与时间界的 Lean 主定理 |

- 03.03.01 的图卡索引与基本界已形式化；FPT 主定理仍为部分形式化。
- 03.03.02 的 $\exists\mathbb R$ 归约框架已建立，主定理待证。

- Subsection Tools：暂无
- Lean 入口：`lean/Q1/Section03_ParametricComplexity/Subsection03_Parametric/Main.lean`

## 依赖

- **03.03.01**：依赖 00.03.02 的 $\omega\le\ell$ 与 $\dim W\le2\ell$，以及 03.01.04 的固定参数 $\beta_\Psi$ 界、03.02.01 的图卡计数。
- **03.03.02**：依赖 03.02.01 与 03.03.01 的算法与时间界；$\exists\mathbb R$ 归属只依赖归约，不依赖后端。
- 外部条件：Renegar 型实代数判定后端。
