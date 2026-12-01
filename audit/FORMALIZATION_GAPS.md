# 形式化缺口登记

原则：**缺口按声明登记，不按文件登记**。一个文件可以同时含已完成的引理与未完成的主定理；"文件能编译"与"命题已形式化"是两件事。

字段：数学命题 | 纸面状态 | 现有 Lean | 缺什么 | 为什么暂时难 | 建议先做的弱版本。

## G1（00.01.01 / C4）实核基到复谱的打包定理

- 命题：实数据 $(A,C,L_0)$ 的核基 $N$ 复化后仍是复化矩阵的核基，且 `DECℂ` 与压缩条件等价（一条定理）。
- 纸面：03 行（01.03.04 的完备性用过）。
- 现有 Lean：三块齐备（`exists_kernel_basis_matrix`、`range_mulVecLin_eq_ker_map_complex`、`DEC_complex_iff_compressed`），**没有打包**。
- 缺什么：一条以实 `N` 为输入、结论为 `DECℂ ↔ ∃ R, 压缩两条件` 的定理。
- 难在哪：不难，只是没人写；`DEC_complex_iff_compressed` 已经把 `hN` 作为假设，组合是纯逻辑拼接。
- 建议：PR-3 新增 `realKernelBasis_to_compressed`，用 `rank_map_ofReal_any` 把 `k` 对上，再把 `hN` 由 `KernelLift` 提供。

## G2（00.01.01 / C7）实系数铅笔的 gcd 判据

- 命题：实系数铅笔的极大子式无公共复根 $\iff$ gcd 为非零常数（论文 Claim 2(iii) 的实数据版本）。
- 纸面：完整。
- 现有 Lean：`pencilMinors_gcd_isConst_iff_no_common_complex_root` 只覆盖 $\mathbb Q$ 系数（Claim16Gcd.lean:214），且登记在 Claim 16 名下。
- 缺什么：实系数版本；以及把该声明登记到 Claim 2 的映射里。
- 难在哪：Mathlib 的 `Polynomial` gcd 在一般域上可用，但"无公共复根 $\iff$ gcd 常数"需要代数闭包上的根存在性； $\mathbb Q$ 版已写，实系数版可经 `map` 到 $\mathbb C$ 归约，但要处理 `FamilyGcdIsConst` 的定义域。
- 建议：先做 $\mathbb R$ 系数的弱版本（用 $\mathbb C$ 上的根判据 + 系数映射），再决定是否替换 $\mathbb Q$ 版。

## G3（01.03.01 / 01.03.02）Renegar 后端

- 命题：Theorem 1、Theorem 2 的位界。
- 纸面：完整（条件于后端）。
- 现有 Lean：`theorem1_conditional_params_fixedDeg`、`theorem2_fpt_conditional`，形式是"给定后端满足规格，则算法有该界"。
- 缺什么：后端本身的正确性（Renegar 过程）与可执行实现。
- 难在哪：Renegar 的完整形式化是独立的大工程。
- 建议：保持 `[Lean-conditional]` 登记；不把条件性写成无条件。

## G4（01.03.01）算法 1/2 的正确性

- 命题：chart 系统与原可行性问题的等价（论文层面）。
- 纸面：论文 §III 有论证。
- 现有 Lean：无（`claims.md` 明确 `[Paper]`）。
- 缺什么：`Phi_{ω,J}` 与 `DEC` 的等价定理。
- 难在哪：需要把实代数可行性、chart 选择、秩一致性串起来。
- 建议：先做 $r=0$ 分支（已有 `prop4_r0_iff_spectral`），再做固定阶。

## G5（03.03.02）Paper V 固定行定理 28、29

- 命题：固定行纤维与固定行谱因子。
- 纸面：完整（2026-11-30 更正）。
- 现有 Lean：只有 `Models/PrescribedRows/FixedRow.lean` 的定义与退化分支。
- 缺什么：两条定理的完整形式化。
- 难在哪：需要 incidence 维数论证的复几何形式化。
- 建议：先做 $a=0$ 退化分支（已有）与"固定行纤维是 $r$ 个陪集之积"的集合层面版本。

## G6（04.01.01） $W_{\max}=\rho(\mathcal O)$ 与右块提取

- 命题：可行 $W$ 落在右块； $W_{\max}=\rho(\mathcal O)$、 $\rho^{-1}(W_{\max})=\mathcal O$。
- 纸面：完整（依赖 Kronecker 标准形）。
- 现有 Lean：无。
- 缺什么：Kronecker 标准形的形式化，或至少"受限铅笔满射 $\Rightarrow$ 无右块外分量"的线性代数版本。
- 难在哪：Mathlib 没有 Kronecker 标准形。
- 建议：先形式化" $\rho$ 的核与像"与 $W_{\max}$ 的线性代数刻画（不依赖标准形），把标准形部分留作缺口。

## G7（04.01.02） $\mathbb P^1$ 上的丛上同调

- 命题： $H^1(\mathcal K(-1))=0$、 $\mathcal K$ 可裂且 $e_j\ge0$、维数公式。
- 纸面：完整（长正合列 + Grothendieck）。
- 现有 Lean：无。
- 缺什么： $\mathbb P^1$ 上 $\mathcal O(d)$ 的上同调、分裂定理。
- 难在哪：需要射影几何/层论的形式化基础，Mathlib 覆盖有限。
- 建议：暂缓；先把"核丛类型 $(e_j)$ $\Rightarrow$ 维数"作为组合恒等式独立形式化（不依赖上同调）。

## G8（04.02.01）选列充分性

- 命题：固定分裂型下，Hall + 最大紧集的一般独立代表 $\Rightarrow$ 存在处处独立的列。
- 纸面：完整（闭包维数 + 超越次数两条）。
- 现有 Lean：组件（`PinnedRankSurplus`、`PinnedExceptional`、`PinnedTightSets`、`PinnedRado`），充分性主体未形式化。
- 缺什么：坏参数投影的维数下降、好集非空、有理点存在。
- 难在哪：需要代数几何的维数/闭包语言。
- 建议：先做"固定 $B$ 后商空间独立"的组合部分，几何部分留在 Research。

## G9（04.03.01）多轮超平面限缩

- 命题：逐层缩小允许列空间直到每列成直线，且不丢可行解、终止。
- 纸面：完整（单步有引理，递归与终止在论文）。
- 现有 Lean：单步（`PinnedHyperplane*`）。
- 缺什么：递归定义、终止度量、每轮不变式。
- 建议：把"轮数 $\le$ 维数差"与"每轮保持可行解"形式化，单步引理复用。

## G10（04.03.02）位复杂度账本

- 命题： $T\le C n^{17}H_0^2$（符号化 Level 1）。
- 纸面：完整（常数未数值化）。
- 现有 Lean：无。
- 缺什么：位代价模型、各原语位界、跨轮高度。
- 建议：先形式化"精确除法与 Bareiss 的位代价"这一层（旧树已有 `Bareiss*` 模块可参考），再拼总账；同时按行槽模型重做一次（见 04.03.02 的"账本适用范围"）。

## G11（03.02.01）Paper V 定理 13 的 incidence 论证

- 命题： $q>d'$ 且共通方向时，坏 $\Rightarrow$ 一致坏。
- 纸面：完整。
- 现有 Lean：只有 covering step（`UnionZeros.lean`）。
- 缺什么：incidence variety 的维数与不可约性。
- 建议：暂缓；先把"纤维参数化 + 特化引理"部分巩固（已有）。

## 汇总

| 类别 | 条目 |
|---|---|
| 只差拼接、可近期完成 | G1、G2（弱版本）、G9（递归骨架） |
| 依赖 Mathlib 缺失、需自建基础 | G6、G7、G10 |
| 依赖复几何形式化 | G5、G8、G11 |
| 论文级、保持条件性登记 | G3、G4 |
