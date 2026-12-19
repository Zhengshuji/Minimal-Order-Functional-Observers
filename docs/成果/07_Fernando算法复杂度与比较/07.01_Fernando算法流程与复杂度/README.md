# 07.01 Fernando 链长算法的流程与位复杂度
> 基于 https://aus01.safelinks.protection.outlook.com/?url=https%3A%2F%2Fgithub.com%2Ftyronefernando00-design%2FFODC&data=05%7C02%7Ctyrone.fernando%40uwa.edu.au%7C9db58c183d4b45b40b0308df505eb779%7C05894af0cb2846d8871674cdb46e2226%7C0%7C0%7C639318040014626860%7CUnknown%7CTWFpbGZsb3d8eyJFbXB0eU1hcGkiOnRydWUsIlYiOiIwLjAuMDAwMCIsIlAiOiJXaW4zMiIsIkFOIjoiTWFpbCIsIldUIjoyfQ%3D%3D%7C0%7C%7C%7C&sdata=CvfpCWD1iwwT1jPi1kG0BcIyHyedjlPEn%2FANKf9K084%3D&reserved=0

## 1. 问题与记号

设 $n,p,r_0\in\mathbb Z_{>0}$，$p+r_0\le n$，输入为

$$
A\in\mathbb Q^{n\times n},\qquad C\in\mathbb Q^{p\times n},\qquad
L_0\in\mathbb Q^{r_0\times n}.
$$

以 $[X;Y]$、$[X,Y]$ 分别表示纵向、横向拼接。记

$$
M=[C;L_0],\quad \mathcal O=[C;CA;\ldots;CA^{n-1}],\quad
n_0=\operatorname{rank}\mathcal O.
$$

**假设 1（独立性与功能可观性）。**

$$
\operatorname{rank}M=p+r_0,\qquad
\operatorname{rank}[\mathcal O;L_0]=n_0.
$$

**计算任务。** 给定上述三元组，求任意配极条件下的最小阶数值 $q_{\min}$。以 $\mathcal L$ 表示稠密有理输入的二进制编码长度，以 $T$ 表示位操作次数。

**依据。** §3 的前缀判据与最大剖面公式取自 [Fernando，arXiv:2609.37992v3，Theorem 11、Lemma 6、Theorem 12](https://arxiv.org/pdf/2609.37992v3#page=12) 在 [FODC 公式模块](https://github.com/tyronefernando00-design/FODC/blob/c83f59f689cd4d1cf1f0b6e9a27e00474e3a7dbc/solver_src/min_order_formula_v2.py) 中的表述。定理 1 分析该判据的确定性直接展开实现。

## 2. 链空间与谱秩

**定义 1（链空间）。** 对 $1\le k\le n$，令

$$
M_k=[M;MA;\ldots;MA^{k-1}],\quad
\mathcal N_k=\ker M_k,\quad d_k=\dim\mathcal N_k.
$$

取 $\mathcal N_k$ 的基矩阵 $B_k\in\mathbb Q^{n\times d_k}$。定义

$$
\rho_0=\operatorname{rank}[C;CA]-p,\qquad
\rho_k=\dim(CA^k\mathcal N_k).
$$

**命题 1（秩差与单调性）。**

$$
\begin{aligned}
\rho_k&=\operatorname{rank}[M_k;CA^k]-\operatorname{rank}M_k,\\
\min(p,n-p)&\ge\rho_0\ge\rho_1\ge\cdots\ge\rho_n=0.
\end{aligned}
$$

**证明。** 由秩零化度定理，

$$
\rho_k=\dim\ker M_k-\dim\ker[M_k;CA^k].
$$

同理 $\rho_0=\dim(CA\ker C)\le\min(p,n-p)$。由

$$
\mathcal N_1\subseteq\ker C,\qquad
A\mathcal N_{k+1}\subseteq\mathcal N_k
$$

得 $\rho_1\le\rho_0$ 及 $\rho_{k+1}\le\rho_k$。由 Cayley–Hamilton 定理，

$$
CA^n\mathcal N_n\subseteq\sum_{i=0}^{n-1}CA^i\mathcal N_n=\{0\}.
\qquad\square
$$

**推论 1.1。** 假设 1 下 $\rho_0\ge1$。

**证明。** 若 $\rho_0=0$，则 $\operatorname{row}(CA)\subseteq\operatorname{row}C$。归纳得 $\operatorname{row}\mathcal O=\operatorname{row}C$，从而

$
\operatorname{row}L_0\subseteq\operatorname{row}\mathcal O=\operatorname{row}C
\Longrightarrow \operatorname{rank}M=p<p+r_0,
$

与假设 1 矛盾。$\square$

**定义 2（谱秩）。** 取 $\ker\mathcal O$ 的基矩阵 $U$，将其扩充为 $\ker[C;CA]$ 的基矩阵 $[U,V_c]$。记

$$
h=n-p-\rho_0,\qquad v=h-(n-n_0),\qquad
T_0(\lambda)=[U,(\lambda I-A)V_c].
$$

其中 $h,v$ 分别为 $T_0,V_c$ 的列数。令

$$
\begin{aligned}
H_k(\lambda)&=[T_0(\lambda),B_k],\\
\sigma_k&=\operatorname{rank}_{\mathbb Q(\lambda)}H_k-h,\\
\mu_k&=\min_{\lambda\in\mathbb C}\operatorname{rank}_{\mathbb C} H_k(\lambda)-h.
\end{aligned}
$$

**命题 1.1（全频满列秩）。** 对任意 $\lambda\in\mathbb C$，

$
\operatorname{rank}_{\mathbb C}T_0(\lambda)=h,\qquad
0\le\mu_k\le\sigma_k\le\rho_0.
$

**证明。** 以下空间均复化。令 $\mathcal U=\ker\mathcal O$。由 Cayley–Hamilton 定理，$A\mathcal U\subseteq\mathcal U$。设

$
Ua+(\lambda I-A)V_cb=0,\qquad x=V_cb.
$

则 $Ax-\lambda x\in\mathcal U$。由归纳法，

$
A^ix-\lambda^ix\in\mathcal U
\Longrightarrow CA^ix=\lambda^iCx=0\qquad(i\ge0).
$

故 $x\in\mathcal U\cap\operatorname{im}V_c=\{0\}$，从而 $b=0$，$a=0$。

又 $CU=CV_c=CAV_c=CB_k=0$，故 $CH_k(\lambda)=0$。由特化不增秩，

$
h\le h+\mu_k\le h+\sigma_k\le n-p=h+\rho_0.\qquad\square
$

## 3. 前缀判据与最大剖面

**定义 3（系数矩阵）。** 令 $J=\rho_0-1\ge0$。对前缀 $\kappa=(k_1,\ldots,k_j)$，要求

$
1\le j\le J,\qquad n\ge k_1\ge\cdots\ge k_j\ge1,\qquad k_i\in\mathbb Z.
$

置

$$
P_\kappa=[T_0(\lambda),B_{k_1}x_1,\ldots,B_{k_j}x_j],\qquad
\mathcal I_\kappa=\prod_{i=1}^j\{1,\ldots,d_{k_i}\}.
$$

其中 $x_i$ 为 $d_{k_i}$ 维不定元列。对任意 $h+j$ 元行集 $I$，按列的多线性展开

$$
f_I=\det P_\kappa[I,:]
=\sum_{\alpha\in\mathcal I_\kappa}\sum_{u=0}^v
(F_I)_{u,\alpha}\lambda^u\prod_{i=1}^j x_{i,\alpha_i}.
$$

仅 $V_c$ 对应的 $v$ 列含 $\lambda$，故 $\deg_\lambda f_I\le v$。

**引用判据（Fernando，Theorem 11）。** 设前 $j-1$ 项可行，$k=k_j$。先检验

$$
\rho_k\ge j,\qquad\mu_k\ge j. \tag{1}
$$

若任一不成立，则拒绝。若 (1) 成立，则

$$
\operatorname{Accept}(\kappa)=
\begin{cases}
1,&\sigma_k>j,\\
\mathbf 1\{\operatorname{rank}F_I=1\},&\sigma_k=j,
\end{cases} \tag{2}
$$

第二行任选一个满足 $f_I\not\equiv0$ 的行集。由 Theorem 11 式 (20) 后的说明，可行性蕴含所有此类子式均通过检验，反向只需检验其中一个。由 $\sigma_k\ge\mu_k$，两种情形穷尽。

**命题 1.2（非零子式存在性）。** 若 $\mu_{k_i}\ge i$ 对 $1\le i\le j$ 成立，则存在 $|I|=h+j$ 使 $f_I\not\equiv0$。

**证明。** 固定 $\lambda=0$。由 $\mathcal N_{k_1}\subseteq\cdots\subseteq\mathcal N_{k_j}$，

$
\dim(\operatorname{im}T_0(0)+\mathcal N_{k_i})
=\operatorname{rank}H_{k_i}(0)\ge h+i.
$

从 $W_0=\operatorname{im}T_0(0)$ 出发，若 $\dim W_{i-1}=h+i-1$ 且 $W_{i-1}\subseteq W_0+\mathcal N_{k_i}$，则可取

$
z_i\in\mathcal N_{k_i}\setminus W_{i-1},\qquad
W_i=W_{i-1}\oplus\langle z_i\rangle.
$

由命题 1.1 及嵌套性，递推至 $\dim W_j=h+j$。写 $z_i=B_{k_i}x_i$，则 $P_\kappa$ 在此特化下满列秩，故至少一个最大子式非恒零。$\square$

**算法 1（逐项求最大剖面）。** 置

$$
b_0=\max(\{k:\rho_k>0,\ 1\le k\le n\}\cup\{0\}),\qquad
J=\rho_0-1.
$$

对 $j=1,\ldots,J$ 依次作

$$
b_j=\max\bigl(\{k:1\le k\le b_{j-1},\
\operatorname{Accept}(b_1,\ldots,b_{j-1},k)=1\}\cup\{0\}\bigr).
$$

按 $k$ 递减试探，首次接受即停止本轮。若 $b_j=0$，则余项置零。按 Fernando Theorem 12 输出

$$
q_{\min}=n_0-p-\sum_{j=1}^J b_j. \tag{3}
$$

**命题 2（递推正确性）。** 由 Fernando Lemma 6，可行剖面补零至长度 $J$ 后存在分量序最大元 $b^*$。采用 Theorem 11 的判据，则 $b=b^*$。

**证明。** 若 $J=0$，结论显然。若 $b_1^*>0$，由 (1) 得 $\rho_{b_1^*}\ge1$，故 $b_1^*\le b_0$。其余位置由非增性得 $b_j^*\le b_{j-1}^*$。对 $j$ 归纳。设 $b_i=b_i^*$（$i<j$）。若 $b_j^*>0$，则该值可行，故 $b_j\ge b_j^*$。若 $b_j^*=0$，同一不等式显然成立。若 $b_j>b_j^*$，则存在第 $j$ 项超过 $b_j^*$ 的可行延拓，与最大性矛盾。$\square$

**引理 1（调用次数）。** 记 $s=\#\{j\ge1:b_j>0\}$，$N_{\rm test}$ 为前缀判据调用次数。则

$$
N_{\rm test}=b_0-b_s+s+\mathbf 1_{\{s<J\}}b_s\le b_0+J.
$$

**证明。** 第 $j\le s$ 轮试探 $b_{j-1}-b_j+1$ 次。若 $s<J$，末轮另试探 $b_s$ 次。求和即得，$s=0$ 时取空和为零。$\square$

## 4. 子程序的位复杂度

**引理 2（预处理）。** $B_k,U,V_c$ 可在 $\operatorname{poly}(\mathcal L)$ 位时间内构造，其元素位长亦为 $\operatorname{poly}(\mathcal L)$。

**证明。** 取输入分母之积 $D$，令 $\widehat A=DA$、$\widehat M=DM$。以 $H\ge1$ 界住两矩阵元素的绝对值，则

$$
\log_2(DH)=O(\mathcal L),\quad
MA^i=D^{-(i+1)}\widehat M\widehat A^i,\quad
\max_{a,b}|(\widehat M\widehat A^i)_{ab}|\le n^iH^{i+1}.
$$

对 $0\le i\le n$，清分母后各块元素位长为 $O(n(\mathcal L+\log(n+1)))$。矩阵 $M_k$ 至多有 $n^2$ 行、$n$ 列。

若整数矩阵元素位长至多为 $B$，则其 $m$ 阶子式 $\Delta$ 满足 Hadamard 界

$$
|\Delta|\le m^{m/2}2^{mB}.
$$

用无分数消元选取主元，以主元子式之比表示核基坐标，位长为 $O(n(B+\log(n+1)))$。再从 $\ker[C;CA]$ 的基中选列扩充 $U$ 即得 $V_c$。$\square$

**引理 3（一次矩阵束的最小秩）。** 设 $H(\lambda)=H_0+\lambda H_1$ 为 $n$ 行有理矩阵束，令

$$
s=\operatorname{rank}_{\mathbb Q(\lambda)}H.
$$

则 $s=\max_{0\le t\le n,\ t\in\mathbb Z}\operatorname{rank}H(t)$。若 $s>0$，取任一非恒零 $s$ 阶子式 $\Delta$，记其不同首一不可约因子集为 $\mathcal G$。则

$$
\min_{z\in\mathbb C}\operatorname{rank}H(z)
=\min\left(\{s\}\cup
\left\{\operatorname{rank}_{K_g}H(\bar\lambda):g\in\mathcal G\right\}\right),
\quad K_g=\mathbb Q[\lambda]/(g). \tag{4}
$$

**证明。** $s=0$ 时 $H\equiv0$。若 $s>0$，则

$$
\deg\Delta\le s\le n,\qquad
\operatorname{rank}H(z)<s\ \Longrightarrow\ \Delta(z)=0.
$$

故 $0,\ldots,n$ 中至少一点达到秩 $s$。对每个 $g$ 的根 $z$，嵌入 $K_g\hookrightarrow\mathbb C$ 将 $\bar\lambda$ 映至 $z$，保持所有子式的零性，故 (4) 成立。$\square$

**推论 1。** 全部 $\sigma_k,\mu_k$ 可在 $\operatorname{poly}(\mathcal L)$ 位时间内计算。

**证明。** 在达到秩 $s$ 的点选取主元子式，经 $n+1$ 点插值恢复 $\Delta$。由引理 2 的子式界及插值公式，清分母后的次数与系数位长均为 $\operatorname{poly}(\mathcal L)$。采用 [Lenstra–Lenstra–Lovász（1982）](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/Lovasz/LovaszLenstraLenstrafactor.pdf) 的 有理多项式因式分解算法求 $\mathcal G$。

令 $e=\deg g$，$R_g$ 为 $K_g$ 在幂基下的正则表示，逐块作用于矩阵。由限制标量公式，

$$
\operatorname{rank}_{\mathbb Q}R_g(H(\bar\lambda))
=e\operatorname{rank}_{K_g}H(\bar\lambda).
$$

其中 $R_g(a+b\bar\lambda)=aI_e+bR_g(\bar\lambda)$，$R_g(\bar\lambda)$ 为伴随矩阵。由 $e\le n$、$|\mathcal G|\le n$，所需有理消元次数、矩阵规模与元素位长均为多项式量级。$\square$

**引理 4（临界检验）。** 置 $D_\kappa=|\mathcal I_\kappa|=\prod_i d_{k_i}$。在 (2) 的临界分支，确定非零子式并检验其系数矩阵秩一的位代价至多为

$$
D_\kappa\operatorname{poly}(\mathcal L).
$$

**证明。** 固定 $I$，令

$$
Y_{t,\alpha}=f_I(t,e_{\alpha_1},\ldots,e_{\alpha_j}),\qquad
0\le t\le v,\quad \alpha\in\mathcal I_\kappa.
$$

由定义 3，

$$
Y=VF_I,\quad V=(t^u)_{0\le t,u\le v},\quad
\det V=\prod_{0\le a<b\le v}(b-a)\ne0.
$$

故 $f_I\not\equiv0\iff Y\ne0$，且 $\operatorname{rank}Y=\operatorname{rank}F_I$。

1. **选取行集。** 对每组 $(t,\alpha)$ 消元求 $P_\kappa(t,e_{\alpha_1},\ldots,e_{\alpha_j})$ 的秩。由前 $j-1$ 项可行及当前 (1)，命题 1.2 适用，故至少一组达到秩 $h+j$。取该组的主元行集 $I$。
2. **检验秩一。** 固定 $I$，逐列生成 $Y$。取首个非零列 $y$ 及 $y_a\ne0$，则

$$
\operatorname{rank}Y=1
\iff \forall\alpha\in\mathcal I_\kappa,\quad
y_aY_{:,\alpha}=Y_{a,\alpha}y.
$$

两步各至多处理 $(v+1)D_\kappa$ 组求值。由引理 2，每组消元、行列式及交叉乘积的位代价为 $\operatorname{poly}(\mathcal L)$。$\square$

## 5. 总时间界

**定理 1（确定性直接展开）。** 在 §1 的维数条件与假设 1 下，采用 Fernando Theorem 11、Lemma 6 与 Theorem 12，算法 1 正确计算 $q_{\min}$。记 $E$ 为进入临界分支的前缀集合。存在与 $J$ 无关的绝对常数 $c,c'>0$，使得

$$
T=O\!\left(\mathcal L^c\left(1+\sum_{\kappa\in E}D_\kappa\right)\right)
=O\!\left(n^J\mathcal L^{c'}\right).
$$

**证明。** 由 Theorem 11 与 Lemma 6，命题 2 给出 $b=b^*$。由 Theorem 12，式 (3) 即为最小阶。由命题 1 及引理 1，

$$
b_0\le n-1,\qquad J\le\min(p,n-p),\qquad
|E|\le N_{\rm test}\le b_0+J=O(n).
$$

由引理 2、推论 1 及引理 4，

$$
\begin{aligned}
T&\le T_{\rm prep}+N_{\rm test}T_{\rm rank}
+\sum_{\kappa\in E}T_{\rm crit}(\kappa)+T_{\rm sum}\\
&\le \operatorname{poly}(\mathcal L)
\left(1+\sum_{\kappa\in E}D_\kappa\right).
\end{aligned}
$$

这里 $T_{\rm rank}$ 为单次秩筛选的统一位代价上界（允许零次调用），$T_{\rm sum}$ 为计算 (3) 的位代价。又

$$
D_\kappa=\prod_{i=1}^j d_{k_i}\le n^j\le n^J,\qquad
\sum_{\kappa\in E}D_\kappa\le(b_0+J)n^J.
$$

由 $n\le\mathcal L$ 得第二界。$\square$

**推论 2（参数化分类）。**

$$
\begin{array}{c|c}
\text{条件}&\text{位时间上界}\\ \hline
E=\varnothing & \operatorname{poly}(\mathcal L)\\
\rho_0=O(1)\ \text{或}\ p=O(1)&\operatorname{poly}(\mathcal L)\\
\text{一般情形}&2^{O(n\log(n+1))}\operatorname{poly}(\mathcal L)
\end{array}
$$

**证明。** 第一行取空和。后两行分别代入 $J\le\rho_0\le p$ 与 $J\le n$。$\square$

**范围。** 定理 1 给出关于 $p$ 的 XP 上界，未给出指数下界。计时止于 (3)，不含见证重建、独立复核与配极。

**实现注记。** FODC 先尝试见证或反证，再调用 `coefficient_rank_one`。默认列数上限为 $200000$，超限抛出 `FormulaError`。定理 1 采用无列数限制的确定性检验。

**因式分解文献。** A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász. *Factoring polynomials with rational coefficients*. Mathematische Annalen **261** (1982), 515–534.
