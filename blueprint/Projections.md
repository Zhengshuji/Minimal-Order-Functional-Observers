# 02.01.02 子空间表示与投影条件蓝图

[正文 02.01.02](../docs/成果/02_等价变形及系统结构研究/02.01_原问题的等价变形/02.01.02_子空间表示与投影条件.md) · [声明与源码](../generated/projections.md) · [实施计划](../management/Plan.md)

本页是 02.01.02 的数学规格与 Lean 声明对照。本条按正文在 $\mathbb C$ 上陈述：
$W=\operatorname{row}(\rho(L))=\operatorname{row}[H\ H_A]$，投影
$\pi_1,\pi_2,\pi_\lambda,\pi_\infty$ 作用于行对空间。各行首列是稳定 ID，
依赖用逗号分隔并排在使用者之前；定义入口不计为证明目标。

<a id="projection.data"></a>

## 数据定义

稳定 ID `projection.data` 对应 §3.1–3.4 的行对映射 $\rho$、行对子空间
$\mathcal T_{\mathrm{pair}}$、$W$、投影与 $U$。定义入口：

定义入口 Q1.LinearAlgebra.RowPair.Definitions

`pairRowMap` 是 $\rho(u)=(uN,uAN)$；`pairRowSpace` 与 `pairSpace` 是
$\mathcal T_{\mathrm{pair}}$ 与 $W$ 的乘积坐标表示；`pi1`、`pi2`、`piLam`、
`piInf` 是四个投影；`compressedPairSpace` 与 `projectionU` 分别给出
$W=\operatorname{row}[LN,LAN]$ 和 $U=\pi_1(W)$。投影和行对子空间的基本性质
复用公共线性代数库；本页的声明只增加压缩数据上的表达。

## 目标

- @projection.condA Q1.LinearAlgebra.RowPair.condA_via_W compression.algebraic §3.5 $(5a)$ 的投影形式
- @projection.condB Q1.LinearAlgebra.RowPair.condB_via_W compression.spectral §3.6 $(5b)$ 的投影形式
- @projection.key Q1.LinearAlgebra.RowPair.pi1_eq_pi2_eq_piLam_iff projection.condA,projection.condB,compression.factor §3.7 关键等式 $\pi_1(W)=\pi_2(W)=\pi_\lambda(W)=U$
- @projection.infinity Q1.LinearAlgebra.RowPair.projections_eq_U_iff projection.key §3.8 含 $\pi_\infty$ 的等价形式

## 底域与量词

- 全部目标在复域上陈述。`C, CA, L, LA` 在前三条中可取为独立矩阵；正文的
  原始数据是 $CA=C A$、$LA=L A$ 的特例，最后一条固定 $LA=L A$。
- `condA_via_W`、`condB_via_W` 与 `pi1_eq_pi2_eq_piLam_iff` 不假设 $N$ 的列
  线性无关，只要求列张成 $\ker[CA;C]$。
- `projection.infinity` 中 $U=\pi_1(W)$；因此 $\pi_\infty(W)=U$ 由定义成立，
  陈述保留该项以对应正文中的 $\pi_\infty$ 记号。

## 复核说明

- $W$ 由 $\rho(L)$ 的行张成；$\pi_1(W)=\operatorname{row}H$、
  $\pi_2(W)=\operatorname{row}H_A$、$\pi_\lambda(W)=\operatorname{row}(\lambda H-H_A)$。
  上述等式是 `condA_via_W`、`condB_via_W` 的语义基础。
- 关键等式的正向使用 $\lambda=0$ 的谱条件得到
  $\pi_1(W)=\pi_2(W)$，再用因子化 $H_A=FH$ 得到
  $\pi_\lambda(W)\subseteq U$；与 $\dim\pi_\lambda(W)=\dim U$ 合得相等。
  反向只需 $\pi_2(W)\subseteq\pi_1(W)$ 与维数相等。
- 含 $\pi_\infty$ 的形式中，反向由 $\lambda=0$ 得
  $\pi_2(W)=\pi_0(W)=U$，再回到关键等式。
- 本条不处理实数据的复化恢复；$W$ 与投影仍按正文只在 $\mathbb C$ 上讨论。
