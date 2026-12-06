# 00.02 子空间与可实现性

## 本节成果

- **00.02.01 可达行对与坐标计数。** 自由行 $r_i$ 的行对 $(H_i,(H_A)_i)=r_iM_{\mathrm{pair}}$ 落在行对空间 $\mathcal T_{\mathrm{pair}}$ 中；取 $\mathcal T_{\mathrm{pair}}$ 的一组基后，$r$ 个自由行对由 $r\,d_0$ 个坐标唯一确定。当 $r\ge1$ 时，
  $$
  k\le d_0\le2k,\qquad d_0\le r\,d_0=\kappa_{\mathrm{obs}}.
  $$
  换基 $N\mapsto NQ$ 只把 $\mathcal T_{\mathrm{pair}}$ 作可逆右乘，$d_0$ 与 $\kappa_{\mathrm{obs}}$ 不变。
- **00.02.02 子空间夹逼与可实现性。** 对任意 $R\in K^{r\times n}$，其压缩行空间满足
  $$
  W_0\subseteq W\subseteq\mathcal T_{\mathrm{pair}},\qquad \dim(W/W_0)\le r.
  $$
  反之，满足这两个条件的任意子空间 $W$ 都可由某个 $R$ 实现；实现 $W$ 的最少自由行数恰为 $t=\dim(W/W_0)$。构造是显式的：取 $W/W_0$ 的一组基在 $\rho(u)=uM_{\mathrm{pair}}$ 下的原像作自由行。

## 接口

| Result | Lean 模块 | 主要声明 |
|---|---|---|
| 00.02.01 | `lean/Q1/Section00_EquivalentReformulation/Subsection02_Subspaces/R00_02_01_AttainablePairs/Main.lean` | `mem_freePairSpace_iff`、`kappaObs_eq_mul_freePairSpace`、`pairCoordinates`、`unique_pair_coordinates`、`attainable_pairs`、`attainable_pairs_matrix` |
| 00.02.02 | `lean/Q1/Section00_EquivalentReformulation/Subsection02_Subspaces/R00_02_02_Sandwich/Main.lean` | `sandwich`、`sandwich_converse`、`sandwich_converse_zero`、`sandwich_criterion` |

- 00.02.01 的维数界与基变换另有 `finrank_le_freePairSpace_of_surjective`、`finrank_freePairSpace_le_two_mul`、`freePairSpace_eq_map_rowPairSpace`、`rowMul_mul`、`rowMulEquiv`、`finrank_freePairSpace_basis_change`、`rowPairMatrix_basis_change`。
- 00.02.02 的 Corollary 1（最少自由行数）由 Claim 1 与 Claim 2 直接得到，没有单独声明。
- 两个模块均已构建通过，未见 `sorry`/`admit`。

- Subsection Tools：暂无
- Lean 入口：`lean/Q1/Section00_EquivalentReformulation/Subsection02_Subspaces/Main.lean`

## 依赖

- **00.02.01**：依赖 00.01.02 的压缩块 $H=LN$、$H_A=LAN$；其余只用行空间与秩的标准性质。
- **00.02.02**：依赖 00.02.01 的行对矩阵 $M_{\mathrm{pair}}$、行对空间 $\mathcal T_{\mathrm{pair}}$，以及 00.01.02 的压缩块 $H,H_A$、$W=\operatorname{row}[H\ H_A]$、$W_0$。
- 本 Subsection 不依赖 00.03；相反，00.03 以本节的子空间 $W$ 为状态变量，把 $(5a)/(5b)$ 写到 $W$ 上。
- 全局输入为原问题数据 $A,C,L_0$ 与自由行块 $R$；全局记号以 `docs/全局定义表.md` 为准。
