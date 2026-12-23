# 有理解恢复与条件复杂度传递

[全节入口](Section02.md) · [预处理](Rational.md) · [目标空间](Geometry.md)

规划稿。设系统数据和候选均有有理编码，$q\ge r_0$，$r=q-r_0$。$M=[N,AN]$，$M^-$ 为预处理给出的同一个内逆。可行性仍对全部复频率测试。先用 **field.rational** 证明有理矩阵的秩、行包含和商维数扩域后不变，可用非零子式及堆叠秩判据。该结论不产生有理见证。

## [02.05.03](../docs/成果/02_等价变形及系统结构研究/02.05_有理构造与位复杂度/02.05.03_矩阵路径的压缩与恢复复杂度.md) · 矩阵路径

- **matrix.forward**（§3.1）。给定可行有理 $L$，构造 $H=LN,H_A=LAN$。用 target.space、field.rational 和 rat.solve 在行基 $B_S$ 中逐行求坐标。用 rat.factor 得 $\hat H=XT$，再求 $\hat H_A=GT$，同一个 $T$ 可用的依据是 target.common 的行空间相等。确认 $X,G$ 满列秩且 $T$ 满行秩。七个输出的总位长与运行成本分别界于 $\mathrm{poly}(\mathcal L+q+b(L))$。
- **matrix.back**（§3.2）。给有理 $X,G,T$，定义 $H=XTB_S,H_A=GTB_S$。前提包括两条压缩判据、前 $r_0$ 行与预处理相符、自由块拼接 $Y$ 的行空间包含于 $\operatorname{row}M$。由 compression.inverse 得 $R=YM^-$，再由 compression.algebraic 与 spectral 验证 $[L_0;R]$。输出 $R,L,H,H_A$ 总位长与运算成本分别界于 $\mathrm{poly}(\mathcal L+q+b(X,G,T))$。不能从坐标矩阵束满秩单独推出可提升性。

测试 $r=0$ 时所有恢复约束落在固定部分。若 $Y$ 不相容，不能用内逆恒等式推出 $YM^-M=Y$。

## [02.05.04](../docs/成果/02_等价变形及系统结构研究/02.05_有理构造与位复杂度/02.05.04_子空间路径的构造与恢复复杂度.md) · 子空间路径

- **space.check**（§3.1–2）。输入是选定的有理行基 $B_W$，$b(W)$ 指其编码长度。两次堆叠秩比较判定 $W_0\le W\le\mathcal T$。通过时用 rat.quotient 返回 $D_W$，其投影为商基，行数 $t=\dim W-\dim W_0$。位长 $b(D_W)+b(t)$ 与成本界于 $\mathrm{poly}(\mathcal L+b(W))$。夹逼成立不代表谱条件成立。
- **space.back**（§3.3）。额外给 $J(W)$，取 $R=D_WM^-$。因 $RM=D_W$，由 pair.realize 与 pair.feasible 得到像恰为 $W$ 的可行 $L$，具有 $r_0+t$ 行。$b(R,L)$ 与成本同界。若 $W=W_0$，返回空自由块。没有有理行基输入时不能默认该成本。

## [02.05.05](../docs/成果/02_等价变形及系统结构研究/02.05_有理构造与位复杂度/02.05.05_计算归约与复杂度传递.md) · 从候选到原问题

| ID | 精确交付 | 必要条件与检查 |
|---|---|---|
| transfer.matrix | §3.1 矩阵求解器返回真见证时，复合 matrix.back 后输出恰有 $q$ 行的原解 | 见证满足相容性与长度界。若仅给肯定回答，无法调用恢复程序 |
| transfer.space | §3.2 子空间求解器交付可行有理基且 $t\le r$ 时，复合 space.back 后补足 $r-t$ 个零行 | 用零填充保秩条件，计入写出所有零行的时间。需要数值参数 $q$，不能悄悄写成 $\log q$ |
| transfer.order | §3.3 若见证达到同域最小 $t_*$，则最少行解的秩为 $\operatorname{rank}L_0+t_*$ | 上界来自新增行数。下界由任意可行解选取保持原行空间的自由行子集得到，实域复用 [R1 与 R3](Foundations.md)。有理域用 [select_rows](../lean/Q1/LinearAlgebra/RowSpace/Selection.lean) 并经 field.rational 将行空间等式扩到复域。若声称实域最优，则要求达到实域最小值 |
| transfer.equiv | §3.4 $P_{\mathbb Q}(q)\iff M_{\mathbb Q}(q)\iff S_{\mathbb Q}(r)$ | 以原问题为中心证明四个箭头。原解到矩阵用 forward，到空间对 $LM$ 取行基并用 pair.realize。逆向分别用两条恢复路线 |
| transfer.cost | §3.4–5 复合判定器和解映射 | 设求解器正确判定、用时 $\mathcal T(\mathcal L,q)$，肯定时输出长度至多 $B(\mathcal L,q)$。总耗时至多 $\mathcal T+p(\mathcal L+q+B)$，输出长度至多 $p(\mathcal L+q+B)$。否定时依等价式直接返回。用非负系数多项式的单调性代入长度界 |

这里 $P$ 是固定行有理解存在性，$M$ 是满足 matrix.back 前提的有理三元组存在性，$S$ 是满足 transfer.space 前提的有理基存在性。判定等价可先于机器成本证明。复杂度依赖 sys.cost、arith.uniform 和实际编码的组合定理。无需假定所有可行实空间都有短有理基。
