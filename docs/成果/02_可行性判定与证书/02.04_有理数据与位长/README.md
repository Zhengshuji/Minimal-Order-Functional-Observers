# 02.04 有理数据与位长

## 本节成果

- **02.04.01 有理基与零化子的位长界。**
  - Claim 1：对 $M\in\mathbb Q^{m\times n}$，$\ker M$ 的基 $N$、$\operatorname{row}M$ 的基 $R_{\mathrm{row}}$、以及满足 $\ker D=\operatorname{row}M$ 的 $D$，都可在 $\operatorname{poly}(m,n,\tau_0)$ 位操作内算出，元素位长 $\le\tau_M$。
  - Proposition 7：$N$、$\mathcal T_{\mathrm{pair}}$、$S$、$\mathcal V_{\mathrm{cand}}$、$W_0$ 的有理基，以及补基矩阵 $E_Q$，都可在 $\operatorname{poly}(\mathcal L_{\mathrm{in}})$ 位操作内算出，元素位长为 $\operatorname{poly}(\mathcal L_{\mathrm{in}})$。

## 接口

| Result | Lean 模块 | 主要声明 |
|---|---|---|
| 02.04.01 | `lean/Q1/Section02_FeasibilityCertificates/Subsection04_RationalData/R02_04_01_RationalBasis/Main.lean` | `exists_rational_bases_bounded`、`exists_row_basis_bounded`、`exists_kernel_basis_bounded`、`exists_annihilator_bounded`、`exists_chart_data_bounded`、`exists_completion_bounded`、`rowSpace_ssMat` |

- 02.04.01 已完整形式化：Claim 1 与 Proposition 7 的 chart 数据均有对应声明。
- 模块构建通过，未见 `sorry`/`admit`。

- Subsection Tools：暂无
- Lean 入口：`lean/Q1/Section02_FeasibilityCertificates/Subsection04_RationalData/Main.lean`

## 依赖

- **02.04.01**：不依赖其他 Result 的证明；只使用有理线性代数、Hadamard 不等式与全局定义中的 $\mathcal T_{\mathrm{pair}},S,\mathcal V_{\mathrm{cand}}$。
- **后继**：03.01.01 用 $\tau_M$ 作为输入派生数据的位长；03.03.01 用 $\mathcal V_{\mathrm{cand}}$ 与 $E_Q$ 作为 chart 的坐标来源。
- 本条与 00 分支的压缩证明无关；它只处理输入矩阵的有理线性代数。
