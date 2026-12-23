# 全列秩矩阵束压缩 · 规格草案

[正文 02.02.01](../docs/成果/02_等价变形及系统结构研究/02.02_矩阵路径的两种压缩/02.02.01_全列秩矩阵束压缩.md) · [前置数学接口](Compression.md)

以下 ID 为预留。尚未登记 Lean 全名或验收。待复核处不得计入完成数量。

## 正向问题

取 $H,H_A\in\mathbb C^{q\times k}$，$H=XB$，其中 $X\in\mathbb C^{q\times\omega}$ 列满秩，$B\in\mathbb C^{\omega\times k}$ 行满秩。记代数条件为 $\operatorname{row}H_A\subseteq\operatorname{row}H$，谱条件为所有复频率下 $\operatorname{rank}(\lambda H-H_A)=\omega$。由 compression.algebraic 和 compression.spectral 可在原始数据满足核空间假设时返回原判据。

| 预留 ID | 精确目标 | 证明责任 |
|---|---|---|
| column.factor | §3.2 代数条件等价于 $\exists G\in\mathbb C^{q\times\omega}, H_A=GB$ | $X$ 有左逆，故 $\operatorname{row}H=\operatorname{row}B$。逐行因子化，反向验证包含 |
| column.rank | §3.3 给定 $H_A=FH,\ G=FX$，对所有 $\lambda$，$Q=\lambda X-G=(\lambda I-F)X$，$\lambda H-H_A=QB$ 且 $\operatorname{rank}(QB)=\operatorname{rank}Q$ | 先展开，再用 $B$ 的右逆得到反向秩界。把秩保持从矩阵束恒等式中分离以便复用 |
| column.spectral | §3.4 同一 $F,G$ 下，谱条件等价于 $\forall\lambda,\operatorname{rank}Q(\lambda)=\omega$ | column.rank 逐点改写。$G$ 先于频率固定 |

## 反向问题

§3.5 的“$X,G$ 满足 $(5a)(5b)$”缺少直接的类型解释。建议在坐标层采用以下表述，语义复核后才能冻结。这里无需预先给定 $H,H_A$ 或原始 $L$。

| 预留 ID | 精确目标 | 证明责任 |
|---|---|---|
| column.recover | 给定满列秩 $X$ 与同形 $G$，若所有 $\lambda X-G$ 均满列秩，则对任意满行秩的 $B\in\mathbb C^{\omega\times k}$，$H=XB,H_A=GB$ 满足上述两个压缩条件 | $X$ 的左逆 $J$ 给出 $F=GJ$。用 $B$ 的右逆保持秩。此处只恢复压缩对 |
| column.lift | §3.6 若固定行满足 $X_0B=L_0N,G_0B=L_0AN$，且 $\operatorname{row}[X_fB,G_fB]\subseteq\operatorname{row}[N,AN]$，则任取 $M_{\mathrm{pair}}$ 的内逆 $J$，同一复矩阵 $R=[X_fB,G_fB]J$ 恢复两块 | 调用 compression.lift，恢复公式另用 compression.inverse。固定行块中的 $G_0$ 与 §3.2 的存在见证分开命名 |

§3.7 另留两个审核项。column.valid 要求在核空间假设下将恢复的压缩条件经 compression.algebraic、compression.spectral 送回两条原始复域判据。column.choice 讨论改变 $B$ 或内逆是否可能得到不同输出，[全节 H](Section02.md) 已给出一组共同见证，尚待审定正文量词。改变 $B$ 后必须重新检查固定行相容性和行包含。实设计与性能暂不在这两项内。

## 分派前的核对

- 秩分解若作为输入，只登记假设。若承诺对任意 $H$ 给出该分解，另列存在性及其来源。
- 测试 $\omega=0$、无自由行、$B$ 为宽矩阵。去掉满行秩时取 $B=0$ 和非零 $Q$，即可发现秩保持失败。
- §3.7 各类非唯一性分别登记，核对固定哪些对象。特别地，固定 $B$ 后由 $H_A=GB$ 右乘右逆可得 $G$ 唯一。
- 首轮仅交付 column.factor、column.rank 的独立规格与外部引理来源。复核后才扩至后续节点。
