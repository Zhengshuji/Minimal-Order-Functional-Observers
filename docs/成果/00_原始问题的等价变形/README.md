# 00 原始问题的等价变形

Section 00 汇总：原始功能观测器问题的等价变形与结构刻画。

| Subsection | 主题 | Result |
|---|---|---|
| 00.01_压缩空间与秩恒等式 | 压缩空间与秩恒等式 | 00.01.01、00.01.02、00.01.03 |
| 00.02_子空间与可实现性 | 子空间与可实现性 | 00.02.01、00.02.02 |
| 00.03_投影与结构界 | 投影与结构界 | 00.03.01、00.03.02、00.03.03 |

- Section Tools：暂无
- Lean 入口：`lean/Q1/Section00_EquivalentReformulation/`

## 核心命题（按类型）

- **Theorem**：无
- **Proposition**：编号按 Subsection 独立排列（00.01 为 Proposition 1–3，00.02 为 1–2，00.03 为 1–3）
- 具体编号与逐篇结论见各 Result 的 §2.5；全项目分级见[核心成果摘要](../../核心成果摘要.md)。

## 主要内容

Section 00 把原始观测器问题改写为压缩形式。00.01 沿 $\ker[C;CA]$ 压缩，得到秩恒等式与压缩判据（行空间、因子化、每点秩、秩相等四种形式），并把压缩矩阵束经秩分解写成全列秩形式 $P=QB$。00.02 把自由行换成行对空间 $\mathcal T_{\mathrm{pair}}$ 与子空间 $W$，给出夹逼 $W_0\subseteq W\subseteq\mathcal T$、商维数界与逆向可实现性，以及坐标计数 $\kappa_{\mathrm{obs}}=r\,d_0$。00.03 把两条压缩条件翻译为投影条件 $\pi_2(W)\subseteq\pi_1(W)$、$\dim\pi_\lambda(W)=\dim\pi_1(W)$，并给出结构界 $\omega+1\le\dim W\le 2\omega$ 与投影落在 $S$ 的结论；00.03.03 把坐标变换的整数补基、清分母与位长估计单独整理。

## 符号约定（Section 00 内统一）

| 符号 | 含义 | 定义处 | 备注 |
|---|---|---|---|
| $C,CA\in K^{p\times n}$，$L,LA\in K^{q\times n}$，$N\in K^{n\times k}$ | 原始数据与压缩矩阵；$\operatorname{col}N=\ker[C;CA]$ | 00.01.02 | 00.01.02 的 $K$ 为任意域 |
| $H=LN$，$H_A=LAN$ | 总压缩块 | 00.01.02、00.02.02、00.03.01、00.03.02 | 行数为 $q=r_0+r$ |
| $r_0$，$r$，$q=r_0+r$ | 规定行数、自由行数、总行数 | 00.02.02、00.03.02 | 00.01.02 只用 $q$ |
| $W=\operatorname{row}[H\ \ H_A]\subseteq K^{1\times 2k}$ | 压缩行空间 | 00.02.02、00.03.01、00.03.02 | $K=\mathbb R$ 时为 $\mathbb R^{1\times 2k}$ |
| $W_0=\operatorname{row}(L_0M_{\mathrm{pair}})$ | 规定行给出的子空间 | 00.02.02、00.03.02 | $M_{\mathrm{pair}}=[N\ \ AN]$ |
| $\mathcal T_{\mathrm{pair}}=\operatorname{row}[N\ \ AN]$ | 行对空间，$d_0=\dim\mathcal T$ | 00.02.01、00.02.02、00.03.02 | 各篇统一写 $\mathcal T_{\mathrm{pair}}$ |
| $\kappa_{\mathrm{obs}}=r\,d_0$ | 坐标数 | 00.02.01 | |
| $S=\operatorname{row}(AN)$，$\ell=\dim S$ | 投影落点空间 | 00.03.02 | $S\subseteq K^k$ |
| $\omega=\operatorname{rank}H=\dim\pi_1(W)$ | 压缩维数 | 00.01.02、00.03.01、00.03.02 | 可行时 $\dim\pi_1(W)=\dim\pi_2(W)$ |
| $\pi_1,\pi_2,\pi_\lambda$ | 投影；$\pi_\lambda(h,g)=\lambda h-g$ | 00.03.01、00.03.02 | 复 $\lambda$ 作用在 $W_{\mathbb C}$ 上 |
| $B$，$d_i$，$D=\prod_i d_i$，$T=DB$，$B^{-1}$，$Y_T=T^{-1}$ | 补基、行分母、清分母因子、整数补基、坐标变换、清分母后的坐标变换 | 00.03.03 | $B^{-1}$ 即 00.03.02 的坐标变换；$Y_T=B^{-1}D^{-1}$ |

注：00.01.02 用任意域 $K$ 陈述（代数核心），Section 00 的应用模型取 $K=\mathbb R$、$\lambda\in\mathbb C$；
实数据到全复频率的桥接已形式化。00.03.01 给出实现行对空间的真实复化，00.03.02 给出复化维数、投影相容及实数据的全复频率结构界。

## Subsection 摘要

- **Subsection01 压缩空间与秩恒等式**：把 (5a)、(5b) 沿 `ker[C;CA]` 压到 `(H,H_A)`，给出压缩判据（行空间、因子化、每点秩、秩相等）。
- **Subsection02 子空间与可实现性**：把自由行换成行对空间 `𝒯` 与子空间 `W`，给出夹逼 `W_0 ⊆ W ⊆ 𝒯`、商维数界与逆向可实现性，以及坐标计数 `κ_obs = r d_0`。
- **Subsection03 投影与结构界**：把两条压缩条件翻译成投影条件 `π₂(W) ⊆ π₁(W)`、`dim π_λ(W) = dim π₁(W)`，并给出结构界 `ω+1 ≤ dim W ≤ 2ω` 与投影落在 `S` 的结论。

## 与其他 Section 的关系

| 方向 | 关系 |
|---|---|
| 前驱 | 无（Section 00 是基础层，不依赖其他 Section） |
| 后继 | Section02 的 02.03.01–03.02.01 使用压缩判据与结构界；Section04 的 04.01.01–04.02.02 使用结构界；Section05 的 05.01.01 使用 `W` 与 `H` 的记号 |
| 被依赖的接口 | 00.01.02 `compression_criterion`；00.03.02 `structure_bound` |
