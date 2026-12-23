# 02.01.02 子空间表示与投影条件蓝图

[正文 02.01.02](../docs/成果/02_等价变形及系统结构研究/02.01_原问题的等价变形/02.01.02_子空间表示与投影条件.md) · [声明与源码](../generated/projections.md) · [全节推导](Section02.md)

本页是 02.01.02 的数学规格与 Lean 声明对照。本条按正文在 $\mathbb C$ 上陈述：
$W=\operatorname{row}(\rho(L))=\operatorname{row}[H\ H_A]$，投影
$\pi_1,\pi_2,\pi_\lambda,\pi_\infty$ 作用于行对空间。定义入口不计为证明目标。

<a id="projection.data"></a>

## 数据定义

稳定 ID `projection.data` 对应 §3.1–3.4 的行对映射 $\rho$、行对子空间
$\mathcal T_{\mathrm{pair}}$、$W$、投影与 $U$。定义入口：

[定义及声明绑定](Projections.index.md)

`pairRowMap` 是 $\rho(u)=(uN,uAN)$；`pairRowSpace` 与 `pairSpace` 是
$\mathcal T_{\mathrm{pair}}$ 与 $W$ 的乘积坐标表示；`pi1`、`pi2`、`piLam`、
`piInf` 是四个投影；`compressedPairSpace` 与 `projectionU` 分别给出
$W=\operatorname{row}[LN,LAN]$ 和 $U=\pi_1(W)$。投影和行对子空间的基本性质
复用公共线性代数库；本页的声明只增加压缩数据上的表达。

## 证明路线与可验收结论

沿用[压缩判据的公共假设](Compression.md)，固定 $H=LN,H_A=TN$。记 $W=\operatorname{row}[H,H_A]$，$U=\pi_1(W)$。对行对 $(x,y)$，有限频率映射取 $\lambda x-y$。所有频率共用同一个 $W$。

| 节点 | 完整结论 | 为什么成立 |
|---|---|---|
| projection.condA | $(5a)\iff\pi_2(W)\subseteq U$ | 坐标投影与取行张成空间可交换，再用 compression.algebraic |
| projection.condB | $(5b)\iff\forall\lambda\in\mathbb C,\ \dim\pi_\lambda(W)=\dim U$ | 频率映射的像由 $\lambda H-H_A$ 的行张成，再用 compression.spectral |
| projection.key | $(5a)\land(5b)\iff(\pi_2(W)=U\land\forall\lambda\in\mathbb C,\ \pi_\lambda(W)=U)$ | 先证包含，再用等维。反向分别取包含与维数即可 |
| projection.infinity | 当 $T=LA$ 时，两条件合取等价于所有有限频率像等于 $U$ 且 $\pi_\infty(W)=U$ | 无穷投影就是第一投影。反向由 $\pi_0(W)=-\pi_2(W)=\pi_2(W)$ 补回第二投影 |

**关键检查。** 零频率给出的是 $\dim\pi_2(W)=\dim U$，还需 condA 的包含才能推出相等。对一般频率，取 compression.factor 的同一个 $F$，由 $\lambda H-H_A=(\lambda I-F)H$ 得到像包含于 $U$，再由 condB 得相等。仅有等维时，平面内两条不同的直线就构成反例。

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
- 本条不处理实数据的复化恢复；$W$ 与投影仍按正文只在 $\mathbb C$ 上讨论。
