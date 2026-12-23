# 从压缩矩阵到最大可行空间

[全节入口](Section02.md) · [满列秩坐标](FullColumn.md) · [投影判据](Projections.md)

本页是数学规格草案，ID 尚未接入 Lean 验收。默认复域。令 $N$ 的列构成 $\ker[C;CA]$ 的基，列数 $k$。取 $\rho(u)=(uN,uAN)$，$\mathcal T=\operatorname{im}\rho$，$W_0=\rho(\operatorname{row}L_0)$。记 $S=\operatorname{row}(AN)$，$\ell=\dim S$。行对使用乘积空间，拼接矩阵与乘积坐标的对应由线性等价保持。

## [02.02.02](../docs/成果/02_等价变形及系统结构研究/02.02_矩阵路径的两种压缩/02.02.02_目标空间坐标化压缩.md) · 在目标空间内选择坐标

给定 $L$，令 $H=LN,H_A=LAN$，假设两条秩条件成立，记 $\omega=\operatorname{rank}H$。

| ID | 目标 | 推导和依赖 |
|---|---|---|
| target.space | §3.1–2 $\operatorname{row}H=\operatorname{row}H_A\subseteq S$ | compression.algebraic 给包含，compression.zero 给等维。最后用 $H_A=L(AN)$ |
| target.coords | §3.3 对任意行基 $B_S\in\mathbb C^{\ell\times k}$，存在同形 $q\times\ell$ 坐标 $\hat H,\hat H_A$，分别右乘 $B_S$ 得 $H,H_A$ | 对 target.space 逐行取坐标。右乘 $B_S$ 单射，故两个坐标行空间仍相等 |
| target.common | §3.4 存在同一行满秩 $T\in\mathbb C^{\omega\times\ell}$ 与列满秩 $X,G\in\mathbb C^{q\times\omega}$，使 $\hat H=XT,\hat H_A=GT$ | 取共同坐标行空间的基。两乘积秩均为 $\omega$，迫使两个左因子都满列秩 |
| target.restore | §3.5–6 对每个 $\lambda$，$P(\lambda)=(\lambda\hat H-\hat H_A)B_S=(\lambda X-G)TB_S$，且两块分别恢复 | 展开乘法。§3.7 比较两组满足分解等式的坐标，恢复值相等；不主张零维时也有不同选择 |

边界检验取 $AN=0$，此时 $\ell=\omega=0$，空坐标仍可恢复。若只给 (5a)，不能从行包含推出 target.space 的等号。

## [02.03.01](../docs/成果/02_等价变形及系统结构研究/02.03_子空间路径的进一步分析/02.03.01_商空间与自由行实现.md) · 自由行与商空间

固定 $r_0$ 行的 $L_0$。为避免在未证明包含时写商空间，先用 $\dim W\le\dim W_0+r$，有包含后再定义 $t(W)=\dim(W/W_0)=\dim W-\dim W_0$。

- **pair.realize**（§3.1–4、6）。对任意子空间 $W$ 和自然数 $r$，存在恰有 $r$ 行的 $R$ 使 $W=W_0+\rho(\operatorname{row}R)$，当且仅当 $W_0\le W\le\mathcal T$ 且满足上述维数界。正向用像空间维数不增；逆向取商基代表，从 $\mathcal T$ 逐行取原像，余下补零。$r=0$ 时恰为 $W=W_0$。
- **pair.feasible**（§3.5）。定义 $J(W)$ 为 $\pi_2W\subseteq\pi_1W$ 且每个复频率的像与 $\pi_1W$ 等维。正文可行性等价于夹逼加 $J(W)$。正向用 projection.condA、condB，反向用 pair.realize 后再用两个等价式。这里得到任一实现均满足判据。
- **pair.minimum**（§3.7–8）。在扩展自然数中定义 $t_*=\min\{t(W):W\text{ 可行}\}$，空集为顶。证明同域的 $q_{\min}=r_0+t_*$。任意设计给出下界，有限时取达到最小值的空间并用 pair.realize；空集时由 pair.feasible 两向排除。向实域迁移须使用[底域规则](Threshold.md)。

## [02.03.02](../docs/成果/02_等价变形及系统结构研究/02.03_子空间路径的进一步分析/02.03.02_结构约束与维数界.md) · 维数界

令 $W$ 可行，$U=\pi_1W$，$\omega=\dim U$。

- **pair.support**（§3.2–3）。由 projection.key 有 $\pi_2W=U$。由 $\rho$ 的第二分量知 $U\subseteq S$，故 $W\subseteq\mathcal T\cap(S\times S)$，更有 $W\subseteq U\times U$。
- **pair.bounds**（§3.1）。$\omega>0$ 时 $\omega+1\le\dim W\le2\omega$。上界用 pair.support。若 $\dim W=\omega$，第一投影为同构，$W$ 为 $U$ 上某个自同态的图。取其复特征值，频率投影不满射，矛盾。需核对有限维非零复空间特征值定理。$\omega=0$ 时只能推出 $W=0$。

## [02.03.03](../docs/成果/02_等价变形及系统结构研究/02.03_子空间路径的进一步分析/02.03.03_最大可行空间与全局存在性.md) · 最大候选与存在性

令 $\mathcal O_j$ 为前 $j$ 层观测空间，$\mathcal O=\mathcal O_n$，$V=\rho(\mathcal O)$。此处 $n\ge1$。以下将正文 §3.4 拆开，避免先假设最大可行空间存在。

1. **max.preimage**（§3.1–2）。$\ker\rho\subseteq\ker(u\mapsto uN)=\mathcal O_2\subseteq\mathcal O$，故 $\rho^{-1}V=\mathcal O$。中间等号用双线性零化子，最后包含用 control.invariant，含 $n=1$。
2. **max.candidate**（§3.4）。$J(V)$。不变性给第一条件。对每个 $\lambda$，$\mathcal O(\lambda I-A)+\mathcal O_2=\mathcal O$，从 $C$ 各行出发递推 $uA=\lambda u-u(\lambda I-A)$。右乘 $N$ 消掉第二项得到满射。
3. **max.contains**（§3.4）。若 $W\le\mathcal T$ 且 $J(W)$，则 $W\le V$。令 $D=\rho^{-1}W$，由第一条件和 $\ker(\cdot N)=\mathcal O_2$ 得 $DA\subseteq D$。每个频率的像相等给出 $D=D(\lambda I-A)+\mathcal O_2$。因此 $D+\mathcal O$ 在右乘下不变，且商 $(D+\mathcal O)/\mathcal O$ 上每个 $\lambda I-A$ 都满射。若商非零，取复特征值矛盾。于是 $D\le\mathcal O$，由 $W\le\mathcal T$ 回到结论。
4. **max.exists**（§3.3–5）。存在固定行可行设计 $\iff W_0\le V\iff\operatorname{row}L_0\le\mathcal O$。仅在该条件下 $V$ 才是固定行问题的最大可行空间。依赖前三项及 pair.feasible。反例取 $n=1,C=0,A=0,N=1,L_0=1$，则 $V=0$ 而 $W_0\ne0$。原文若已全局假定功能可观测，应在该定理接口显式带入。

实现时将商上的诱导算子与“所有频移满射推出零空间”独立为通用引理。若 $N$ 只是核的生成矩阵，以上零化子等式仍可用；坐标维度结论需逐项复核。
