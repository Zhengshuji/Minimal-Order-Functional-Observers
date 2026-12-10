# 04.02 谱下界与紧性

## 本节成果

- **04.02.01 谱下界。** 在 $W_0\ne0$ 时，对每个可行压缩行空间 $W$，
  $$
  a\le\omega\le s_0+t-1,
  $$
  故
  $$
  q_{\min}\ge r_0+\max\bigl(0,a-s_0+1\bigr),
  $$
  其中 $\mathcal U_0=\operatorname{row}(L_0N)$、$\mathcal V_0=\operatorname{row}(L_0AN)$、$a=\dim(\mathcal U_0+\mathcal V_0)$、$s_0=\dim W_0$。这是由 $(5b)$ 导出的下界，与文献中由 $(5a)$ 导出的下界不同。
- **04.02.02 紧性判据。** 下界 $t_{\min}=a-s_0+1$ 取到，当且仅当 $W_0$ 在 $\mathcal T_{\mathrm{pair}}$ 中能扩成图扩张 $W(G,b)$，且 PBH 型秩条件
  $$
  \operatorname{rank}[\lambda I-G\ \ b]=a\quad(\forall\lambda\in\mathbb C)
  $$
  成立。

## 接口

| Result | Lean 模块 | 主要声明 |
|---|---|---|
| 04.02.01 | `lean/Q1/Section04_MinimalOrder/Subsection02_SpectralBounds/R04_02_01_SpectralBounds/Main.lean` | `spectral_extension_bounds`、`spectral_extension_lower_bound`、`spectral_lower_bound_of_DEC_witness`、`qMinℂ_lower_bound`、`qMin_eq_qMinℂ_of_DECℂ_at_qMin` |
| 04.02.02 | `lean/Q1/Section04_MinimalOrder/Subsection02_SpectralBounds/R04_02_02_SpectralBounds/Main.lean` | 图扩张与紧性的 Lean 声明 |

- 04.02.01 的复谱下界与实/复桥已部分形式化；部分声明仍以 `hspec`、`hne` 为假设。
- 04.02.02 在 $E=\mathcal U_0+\mathcal V_0$ 下形式化；一般环境未形式化（见其 3.2、4.1）。

- Subsection Tools：暂无
- Lean 入口：`lean/Q1/Section04_MinimalOrder/Subsection02_SpectralBounds/Main.lean`

## 依赖

- **04.02.01**：依赖 00.03.02 的结构界、04.01.01 的 $t_{\min},q_{\min}$ 定义，以及 00.03.01 的投影形式。
- **04.02.02**：依赖 04.02.01 的下界、04.01.01 的 $t_{\min}$ 与 00.03.02 的结构界。
- 后继：04.03.01 的二分窗口使用 $t_{\min}\le2\ell$。
