# 02.02 谱条件的有限形式

## 本节成果

- **02.02.01 Bézout 次数界。** 设 $f_1,\dots,f_s\in\mathbb R[\lambda]$ 的次数 $\le\omega$ 且在 $\mathbb C$ 中无公共零点，则存在实多项式 $g_1,\dots,g_s$，$\deg g_i<\omega$，使
  $$
  \sum_{i=1}^{s}g_if_i=1.
  $$
  这把“无公共复根”翻译成实系数的 Bézout 关系，并给出统一次数界。
- **02.02.02 次数窗口矩阵。** 把 $\deg g_i<\omega$ 的系数写成窗口矩阵 $Z$：行是 $\lambda^jf_i$（$0\le j<\omega$）的系数向量，列是 $\lambda^0,\dots,\lambda^{2\omega-1}$。则
  $$
  \operatorname{coef}(p)\in\operatorname{row}Z
  \iff
  \exists g_1,\dots,g_s,\ \deg g_i<\omega,\ p=\sum_i g_if_i.
  $$
- **02.02.03 Cauchy–Binet 压缩。** 若 $W\subseteq\mathcal V_{\mathrm{cand}}=\mathcal T_{\mathrm{pair}}\cap(S\times S)$，则 $P$ 只有前 $\ell$ 列可能非零；全部极大子式的 Gram 核可写成
  $$
  K(\lambda,\mu)=\sum_{J\subseteq[\ell],\,|J|=\omega}\det\bigl(P(\lambda)_{:,J}^{\mathsf T}P(\mu)_{:,J}\bigr),
  $$
  只需 $\binom{\ell}{\omega}\le2^\ell$ 个 $\omega$ 阶行列式，不枚举 $\binom{q}{\omega}\binom{k}{\omega}$ 个极大子式。

## 接口

| Result | Lean 模块 | 主要声明 |
|---|---|---|
| 02.02.01 | `lean/Q1/Section02_FeasibilityCertificates/Subsection02_SpectralForms/R02_02_01_BezoutBound/Main.lean` | `exists_bezout_family_real`、`exists_bezout_deg_lt`、`exists_ne_zero_linearCombination`、`isCoprime_of_no_common_root` |
| 02.02.02 | `lean/Q1/Section02_FeasibilityCertificates/Subsection02_SpectralForms/R02_02_02_WindowMatrix/Main.lean` | `windowMatrix`、`windowMatrix_apply`、`windowMatrix_row`、`rowSpace_windowMatrix_eq_windowSet`、`mem_rowSpace_iff_exists_window` |
| 02.02.03 | `lean/Q1/Section02_FeasibilityCertificates/Subsection02_SpectralForms/R02_02_03_GramKernel/Main.lean` | `gramKernelEval_eq_double_sum`、`gramKernelEval_eq_coeff_sum`、`gramKernel_factor`、`tail_columns_zero`、`card_powersetCard_le_two_pow` |

- 三篇均已完整形式化；02.02.03 的 Cauchy–Binet、窗口恒等式、计数与零尾列压缩均有对应声明。
- 三个模块均已构建通过，未见 `sorry`/`admit`。

- Subsection Tools：暂无
- Lean 入口：`lean/Q1/Section02_FeasibilityCertificates/Subsection02_SpectralForms/Main.lean`

## 依赖

- **02.02.01**：不依赖其他 Result；只用标准多项式代数（Lang, *Algebra*）。
- **02.02.02**：依赖 02.02.01 的次数界 $\deg g_i<\omega$。
- **02.02.03**：依赖 00.03.02 的 $\omega\le\ell$ 与零列结构，依赖 02.02.02 的窗口矩阵与 $\Gamma=Z^{\mathsf T}Z$。
- 后继：02.03.02 用本节把 Gram 证书写成有限矩阵问题；03.03.01 用 $2^\ell$ 作为 FPT 的指数因子。
