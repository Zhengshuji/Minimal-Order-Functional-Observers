# 最小自由行数、谱下界与紧性

[全节入口](Section02.md) · [空间与最大性](Geometry.md)

规划中的声明。用 $\mathcal T,W_0,U,\ell,\omega,t_*$ 如空间蓝图。先固定一个设计域 $K$，所有最小值均在同一域上取。频率始终取遍复数。

## 底域规则

**field.extend** 实系统选实核基。实矩阵秩在复化后不变，实子空间的像、和、包含及维数需要对应的复化引理。对实 $W$ 在复化后测 $J$。实设计给出复设计，但反向不能把任意复见证取实部。

**field.realize** 对实夹逼空间，用实商基代表和实原像构造实 $R$。将 pair.realize 的纯线性部分做成一般域版本。对于源自实系统的 $\rho(\mathcal O)$，用实观测矩阵直接得到实候选。若要把复域最小值当作实域最小值，需另证最优见证可下降；本页不默认该断言。有理候选的处理见[复杂度蓝图](Recovery.md)。

## [02.04.01](../docs/成果/02_等价变形及系统结构研究/02.04_最小阶的直接结论/02.04.01_最小阶阈值与结构上界.md) · 阈值

记 $\mathrm{DEC}_K(q)$ 为存在恰有 $q$ 行的同域可行设计。无解时 $m=t_*=\top$。有解时取 $V$ 为 max.exists 的最大空间，$m=t(V)$。

| ID | 数学目标 | 证明责任 |
|---|---|---|
| threshold.structural | §3.1–2 有解时 $t_*\le m\le 2\ell$ | 由 pair.minimum 和 $V\subseteq S\times S$。零空间不用严格下界 |
| threshold.dec | §3.4 对每个 $r\in\mathbb N$，$\mathrm{DEC}_K(r_0+r)\iff t_*\le r$ | 正向取实现像，逆向取最小见证并补零。若无解，两侧均假。用 WithTop 比较，避免对顶做减法 |
| threshold.saturate | §3.3 有解时，对 $b=m,2\ell$，任意 $q\ge r_0+b$ 都有 $\mathrm{DEC}_K(q)\iff\mathrm{DEC}_K(r_0+b)$ | structural 与 dec 使两边为真。转成自然数前取得 $m$ 有限的证据 |

这里只给行数判据。若固定行相关，阶数与总行数不可互换。$W_0=V$ 时测试 $m=0$。

## [02.04.02](../docs/成果/02_等价变形及系统结构研究/02.04_最小阶的直接结论/02.04.02_谱下界与紧性.md) · 谱下界与紧性

采用实设计域，所有频率投影在复化后讨论。假设 $W_0\ne0$，记 $E=\pi_1W_0+\pi_2W_0$，$a=\dim E$，$s_0=\dim W_0$，$d=a+1-s_0$ **按整数计算**。

- **tight.lower**（§3.1–2）。每个可行 $W$ 满足 $a\le\omega\le s_0+t(W)-1$。因 $E\le U$ 且 $W_0\ne0$，可用 pair.bounds 的非零分支。故 $t(W)\ge\max(0,d)$，$q_{\min}\ge r_0+\max(0,d)$，无解时后式按顶解释。
- **tight.space**（§3.5）。对 $d\ge0$，$t_*=d$ 当且仅当存在可行 $W$，两坐标像都为 $E$、维数 $a+1$、每个频率像维数 $a$。正向取最优空间，lower 两端相等并用包含。反向计算相对维数并与下界合并。若 $d<0$，维数 $a+1<s_0$ 排除右侧，左侧不可能等于负数。此时不能将截断后的零下界取等与本等价式混写。
- **tight.graph**（§3.6）。在上述等维空间中，第一投影核为一维，取生成元 $(0,b)$，选线性截面 $h\mapsto(h,Gh)$。得到 $W=\{(h,Gh+\alpha b):h\in E,\alpha\in\mathbb R\}$。反向由 $b\ne0$ 验证参数化单射。截面和生成元都在实域选取。
- **tight.pbh**（§3.7）。在 $d>0$ 下，$t_*=d$ 等价于存在实 $G:E\to E$ 与非零 $b\in E$，图扩张夹在 $W_0,\mathcal T$ 之间且 $\forall\lambda\in\mathbb C,\ \operatorname{rank}[\lambda I-G\ \ b]=a$。先将频率像写成 $(\lambda I-G)E_{\mathbb C}+\mathbb C b$。正向用 tight.space 和 graph；反向零频率恢复第二投影，再经 field.realize 得可行性。

验收必须区分 $d<0,d=0,d>0$。取 $W_0=0$ 时原下界会误排除零设计，因此不可删掉前提。图参数存在性并未给出求解算法。
