# 07.03 嵌套链空间上的秩一检验与最小阶多项式时间算法

**范围。** 沿用 [07.01](../07.01_Fernando算法流程与复杂度/README.md) 的输入假设、记号及 [Fernando §VIII](https://arxiv.org/pdf/2609.37992v3#page=12) 的 Theorem 11、Lemma 6、Theorem 12。以下推导替换式 (2) 的临界分支，仅计算 $q_{\min}$。

## 1. 饱和位置与商空间

设 $\kappa=(k_1,\ldots,k_j)$ 为非增正整数前缀，$1\le j\le J$，$k_1\le n$，且

$$
\rho_{k_i}\ge i,\qquad \mu_{k_i}\ge i\quad(1\le i\le j),\qquad \sigma_{k_j}=j.
$$

置 $E_0=0$，$E_i=\mathcal N_{k_i}$，则 $E_0\subseteq E_1\subseteq\cdots\subseteq E_j$。令 $K=\mathbb Q(\lambda)$，$S=\operatorname{im}_K T_0(\lambda)$，$W_i=S+E_i^K$，其中 $E^K=E\otimes_{\mathbb Q}K$。于是

$$
\dim_K W_0=h,\qquad \dim_K W_i=h+\sigma_{k_i}\ge h+i.
$$

**定义 1。** 称满足 $\dim_K W_i=h+i$ 的位置为饱和位置，约定 $0$ 也计入。依次记为

$$
0=a_0<a_1<\cdots<a_m=j.
$$

对相邻两位置 $a<b$，定义

$$
Q_{ab}=W_b/W_a,\quad d=b-a,\quad
\pi_{ab}:E_b^K\twoheadrightarrow Q_{ab},\quad
R_{ab}=\ker\pi_{ab}=E_b^K\cap W_a.
$$

称 $R_{ab}$ **在有理数域上有定义**，若存在 $R^0\subseteq E_b$ 使 $R_{ab}=(R^0)^K$。

**引理 1（严格维数余量）。** $\dim Q_{ab}=d$，且

$$
\dim\pi_{ab}(E_i^K)=\dim W_i-\dim W_a\ge i-a+1\qquad(a<i<b).
$$

**证明。** 由嵌套性，$W_a+E_i^K=W_i$。由相邻性，$a<i<b$ 时 $\dim W_i>h+i$。$\square$

## 2. 行列式分解

取任意非恒零最大子式 $f_I$，以 $z_i=B_{k_i}x_i$ 表示第 $i$ 个可变列。记

$$
g_{ab}=\det_{Q_{ab}}(\pi_{ab}z_{a+1},\ldots,\pi_{ab}z_b),
$$

其中行列式相对于任选的 $K$ 基计算。

各 $x_i$ 为相互独立的不定元组，即使 $k_i=k_{i+1}$ 也不合并。以下恒等式均在 $K[x_1,\ldots,x_j]$ 中成立。

**引理 2（分块）。** 存在 $c\in K^\times$ 使

$$
f_I=c\prod_{s=1}^m g_{a_{s-1},a_s}.
$$

**证明。** 从 $T_0$ 的列出发，沿 $W_0\subset W_{a_1}\subset\cdots\subset W_j$ 逐次扩基，得基矩阵 $D$。在此基下 $P_\kappa=DB$，其中 $B$ 为分块上三角矩阵，首对角块为 $I_h$，其余对角块为各商空间的投影坐标矩阵。取行集 $I$ 得 $f_I=\det D[I,:]\det B$。非恒零性保证首因子非零。$\square$

**引理 3（末列恢复核）。** 将 $g_{ab}$ 视为末列 $z_b$ 的线性函数，则

$$
R_{ab}=\{z\in E_b^K:g_{ab}(z_{a+1},\ldots,z_{b-1},z)\equiv0\}.
$$

**证明。** 正向包含显然。若 $y=\pi_{ab}z\ne0$，先取 $y$，再按 $i=a+1,\ldots,b-1$ 依次选取 $\pi_{ab}z_i$。第 $i$ 步已有 $i-a$ 个独立向量，由引理 1 可选到其张成空间外的向量。最终 $d$ 个向量构成基，故行列式非零。$d=1$ 时无需追加向量。$\square$

## 3. 等价判据

**定理 1。** 在 §1 的假设下，对任一满足 $f_I\not\equiv0$ 的行集 $I$，07.01 定义 3 的系数矩阵满足

$$
\operatorname{rank}_{\mathbb Q}F_I=1
\iff
\text{每对相邻饱和位置 }a<b\text{ 的 }R_{ab}\text{ 均在有理数域上有定义}.
$$

**证明。** 由 $f_I\ne0$，秩一等价于

$$
f_I=u(\lambda)G(x_1,\ldots,x_j),\quad
0\ne u\in\mathbb Q[\lambda],\quad 0\ne G\in\mathbb Q[x_1,\ldots,x_j].
$$

$(\Rightarrow)$ 固定 $a<b$。在第 $b$ 个槽代入 $z_b=z$，其余槽保留为不定元。由引理 2，各块变量互不相交，其他因子非零。由引理 3，

$$
z\in R_{ab}\iff f_I|_{z_b=z}\equiv0\iff G|_{z_b=z}\equiv0.
$$

最后一式按其余变量取系数，得到关于 $z$ 在 $B_{k_b}$ 下坐标的有理齐次线性方程组。其 $K$ 解空间是有理解空间的扩域。

$(\Leftarrow)$ 若 $R_{ab}=(R^0)^K$，则 $Q_{ab}\simeq(E_b/R^0)^K$。取有理商基，所有 $E_i\hookrightarrow E_b\to E_b/R^0$ 的坐标矩阵均为有理矩阵。因此各 $g_{ab}$ 可取为有理系数多项式。引理 2 给出 $f_I=cG$。比较 $G$ 中任一非零项的系数，得 $c\in\mathbb Q[\lambda]$，故秩一。$\square$

## 4. 有限点算法

**命题 1。** 记 $v$ 为 $V_c$ 的列数。对 $t\in\mathbb Q$ 直接由原矩阵定义

$$
W_a(t)=\operatorname{im}T_0(t)+E_a,\qquad R_{ab}(t)=E_b\cap W_a(t).
$$

则 $R_{ab}$ 在有理数域上有定义当且仅当

$$
R_{ab}(0)=R_{ab}(1)=\cdots=R_{ab}(v). \tag{1}
$$

**证明。** 由 $\mu_{k_i}\ge i$ 与饱和性，$i=a,b$ 时 $\dim W_i(t)=h+i$（$i=0$ 用全频满列秩）。故

$$
\dim R_{ab}(t)=\dim E_b-d=\dim_K R_{ab}.
$$

设 $D_a$ 为 $E_a$ 的有理基矩阵。对任意 $z\in E_b$，

$$
z\in R_{ab}(t)\iff\operatorname{rank}[T_0(t),D_a,z]\le h+a.
$$

右侧等价于所有 $h+a+1$ 阶子式为零。每个子式关于 $t$ 的次数至多 $v$，故

$$
E_b\cap R_{ab}=\bigcap_{t=0}^{v} R_{ab}(t).
$$

有理向量组在 $\mathbb Q$ 与 $K$ 上的秩相同。因此左侧在 $\mathbb Q$ 上的维数等于 $\dim_K R_{ab}$ 当且仅当 $R_{ab}$ 有有理基。右侧达到该维数当且仅当 (1) 成立。$\square$

**注。** 证明只对原矩阵的多项式子式求值，无须将 $K$ 上的商基特化到可能的极点。若 $v=0$，则 $T_0$ 为常矩阵，(1) 自动成立。

## 5. 增量检验与位复杂度

**命题 2（末块判据）。** 若 $(k_1,\ldots,k_{j-1})$ 已可行，令

$$
a=\max\bigl(\{0\}\cup\{i:1\le i<j,\ \sigma_{k_i}=i\}\bigr).
$$

在 §1 的秩条件下，

$$
\operatorname{Accept}(\kappa)=1
\iff R_{aj}(0)=\cdots=R_{aj}(v).
$$

**证明。** 若 $a>0$，则长度 $a$ 的前缀由 Fernando Theorem 11 可行，且在 $a$ 处饱和。将定理 1 用于该前缀，所有终点不超过 $a$ 的块均已通过。追加第 $j$ 项不改变这些块的 $E_i,W_i$ 或端点。若 $a=0$，无旧块。对长度 $j$ 的前缀应用定理 1 及命题 1，唯一待检验的块为 $(a,j)$。$\square$

该命题以旧前缀可行为前提。对独立给定、仅满足 §1 秩条件的前缀，仍须按定理 1 检查全部块。

**算法 1。** 保留 07.01 的秩筛选与逐项搜索。对每次临界试探执行以下步骤。

1. 取命题 2 的 $a$，令 $D_i$ 为 $E_i$ 的有理基矩阵，$D_0$ 为空列矩阵。
2. 对 $t=0,\ldots,v$，求 $[T_0(t),D_a,-D_j]$ 的核。取核基的末 $\dim E_j$ 行并左乘 $D_j$，结果记为 $Z_t$。
3. 当且仅当所有 $1\le t\le v$ 均满足下式时接受

$$
\operatorname{rank}[Z_0,Z_t]=\dim E_j-(j-a).
$$

步骤 2 使用等价式

$$
z\in R_{aj}(t)\iff
\exists u,w,y:\ z=D_jy=T_0(t)u+D_aw.
$$

故 $\operatorname{im}Z_t=R_{aj}(t)$。由命题 1 证明中的等维性，步骤 3 允许 $Z_t$ 含零列或线性相关列。

**定理 2（位时间）。** 在 07.01 的假设下，算法 1 以确定性 $\operatorname{poly}(\mathcal L)$ 位时间计算 $q_{\min}$。

**证明。** 空前缀可行。每轮只在已接受的前缀上追加候选，失败后仅替换末项。由命题 2 归纳可知每次判定与原判据等价。由 07.01 引理 1，子空间交的计算次数至多为

$$
(b_0+J)(v+1)=O(n^2).
$$

每次仅对 $O(n)$ 行、$O(n)$ 列的有理矩阵作核与秩计算。各次直接使用原始基矩阵，不递归使用上轮产生的交空间基。由 07.01 引理 2 的位长界，每次位代价为 $\operatorname{poly}(\mathcal L)$。其余谱秩与预处理代价由 07.01 推论 1、引理 2 控制。$\square$

**推论。** 该改写关于 $\ell=\operatorname{rank}(AN)$ 为 FPT，可取参数因子 $f(\ell)=1$。因此，单凭坐标卡法关于 $\ell$ 的 FPT 界，不能推出其优于这一改写。

**边界。** 以上为本文的数学推导。07.01 的直接展开界仍适用于原枚举方式。定理 2 未分析见证提取、配极与完整证书生成，亦未覆盖冗余目标行。

## 6. 精确算例复核

运行 [scripts/check_section07_prefix.py](../../../../scripts/check_section07_prefix.py)（Python、SymPy）。从有理三元组生成链空间，经 $\mathbb Q[\lambda]$ 上的 Smith 标准形求正常秩与最小秩。独立基准逐个展开最大子式的多项式系数，直接求 $F_I$ 的秩。

| 复核对象 | 数量 | 不一致数 |
|---|---:|---:|
| 56 个系统的临界前缀，定理 1 与命题 1 | 83 | 0 |
| 其中旧块均通过的前缀，命题 2 | 80 | 0 |

直接展开通过 47 次，拒绝 36 次。样本含多块、块长大于一、不可观子空间非零及 $v=0$ 的情形。测试仅核对临界分支，未执行完整 FODC。
