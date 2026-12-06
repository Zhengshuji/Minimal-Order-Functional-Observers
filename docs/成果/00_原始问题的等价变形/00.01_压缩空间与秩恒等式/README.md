# 00.01 压缩空间与秩恒等式

## 本节成果

- **00.01.01 秩恒等式。** 对任意 $P\in K^{m\times n}$、$M\in K^{p\times n}$，若 $N_P\in K^{n\times s}$ 的列张成 $\ker P$，则
  $$
  \operatorname{rank}[P;M]=\operatorname{rank}P+\operatorname{rank}(MN_P).
  $$
  这是压缩理论的基础恒等式；$N_P$ 只要求列张成，不要求列线性无关。
- **00.01.02 压缩判据。** 把原问题的 $(5a)$、$(5b)$ 写到压缩块
  $$
  H=LN,\qquad H_A=LAN,\qquad \omega=\operatorname{rank}H,\qquad P(\lambda)=\lambda H-H_A
  $$
  上：
  - $(5a)\iff\operatorname{row}H_A\subseteq\operatorname{row}H$；成立时存在 $F$ 使 $H_A=FH$、$P(\lambda)=(\lambda I-F)H$；
  - $(5b)\iff\operatorname{rank}P(\lambda)=\omega$ 对每个 $\lambda\in K$；成立时 $\operatorname{rank}H_A=\operatorname{rank}H$；
  - 在代数闭域、$\omega\ge1$ 且 $(5a)$ 成立时，$(5b)$ 等价于全部 $\omega$ 阶子式的 gcd 为非零常数。

## 接口

| Result | Lean 模块 | 主要声明 |
|---|---|---|
| 00.01.01 | `lean/Q1/Section00_EquivalentReformulation/Subsection01_Compression/R00_01_01_RankIdentity/Main.lean` | `rank_fromRows_add_map`、`finrank_range_prod`、`range_mulVecLin_eq_ker_of_forall`、`ker_dualAnnihilator_eq_rowSpace`、`rank_fromRows_eq_rank_add_rank_mul` |
| 00.01.02 | `lean/Q1/Section00_EquivalentReformulation/Subsection01_Compression/R00_01_02_CompressionCriterion/Main.lean` | `claim1_rowSpace`、`claim1_rowSpace_compressed`、`claim2_factor`、`claim3_pointwise`、`claim4_rank_eq`、`compression_criterion` |

- 00.01.01：Lemma 1（湮灭子）与 Proposition 1 均已形式化。
- 00.01.02：Claim 1–4 与 Proposition 2 的前两段已形式化；Claim 5 与 Corollary 3（gcd 判据）尚未形式化。

- Subsection Tools：暂无
- Lean 入口：lean/Q1/Section00_EquivalentReformulation/Subsection01_Compression/Main.lean

## 依赖

- **00.01.01**：不依赖其他 Result；只用标准线性代数（湮灭子恒等式，见 Horn–Johnson, *Matrix Analysis*, 2nd ed., Ch. 0）。
- **00.01.02**：依赖 00.01.01 的 Proposition 1（秩恒等式）与 Lemma 1（湮灭子恒等式）。
- 本 Subsection 不依赖 00.02；相反，00.02 的夹逼与可实现性以 00.01.02 的压缩块 $H,H_A$ 与 $W=\operatorname{row}[H\ H_A]$ 为出发点。
- 全局输入为原问题数据 $A,C,L_0$（以及自由行块 $R$）；全局记号以 `docs/统一符号表.md` 为准。
