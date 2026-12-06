# 02.01 线性约束消元与秩一致性

## 本节成果

- **02.01.01 秩一致判据。** 对 $M\in\mathbb R^{m\times n}$、$c\in\mathbb R^m$，线性系统 $Mb=c$ 的相容性等价于
  $$
  \operatorname{rank}(MM^{\mathsf T})=\operatorname{rank}(MM^{\mathsf T}+cc^{\mathsf T}),
  $$
  也等价于初等对称多项式的析取式
  $$
  \bigvee_{t=0}^{d_1}\bigl[e_t(\Gamma)>0\ \wedge\ e_{t+1}(\Gamma)=0\ \wedge\ e_{t+1}(\Gamma')=0\bigr],
  $$
  其中 $\Gamma=MM^{\mathsf T}$、$\Gamma'=\Gamma+cc^{\mathsf T}$、$d_1=\min(m,n)$。前者适合证明，后者适合写进固定阶算法。

## 接口

| Result | Lean 模块 | 主要声明 |
|---|---|---|
| 02.01.01 | `lean/Q1/Section02_FeasibilityCertificates/Subsection01_RankConsistency/R02_01_01_RankConsistency/Main.lean` | `colMatrix`、`augment`、`augment_mul_transpose`、`rank_augment_eq_iff`、`rank_consistency`、`exists_mulVec_eq_iff_rank_gram`、`elemSymm_pos_iff_rank_ge`、`elemSymm_eq_zero_iff_rank_lt`、`claim8_disjunction` |

- 02.01.01 已完整形式化：秩形式、对称析取式与初等对称函数均已验证。
- 模块构建通过，未见 `sorry`/`admit`。

- Subsection Tools：暂无
- Lean 入口：`lean/Q1/Section02_FeasibilityCertificates/Subsection01_RankConsistency/Main.lean`

## 依赖

- **02.01.01**：不依赖其他 Result；只使用实矩阵、Gram 矩阵、秩与初等对称多项式的标准性质。
- **后继**：03.02.01 用本判据把“存在 $B$”换成多项式条件；02.03.02 的 Gram 证书处理 $\forall\lambda$，与本判据并列出现。
- 本条不依赖 00 分支的压缩结果，也不依赖 02 分支的其他 Result。
