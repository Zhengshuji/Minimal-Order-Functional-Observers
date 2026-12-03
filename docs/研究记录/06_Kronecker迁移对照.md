# 06 Kronecker 线迁移对照（2026-12-04）

> 用途：把旧工作仓库 `？？？/workspace/kronecker/PINNED_*` 的纸面成果，按本仓库的
> Section / Subsection / Result 结构逐条迁移。本文只作迁移账本，不是可引用成果；
> 数学内容以对应 Result 文档为准。

## 1. 映射

| 旧文档（工作仓库） | 目标 Result | 迁移内容 |
|---|---|---|
| PINNED_ORIGINAL_DEC | 06.01.01、06.03.02 | 原始输入到行对空间、G3/G4/G6、提升区间 |
| PINNED_GEOMETRY_CLOSURE | 06.01.02、06.02.01 | 子丛双向对应（H1/H3）、坏参数有理参数化 |
| PINNED_FIXED_SPLITTING | 06.02.01 | 固定型选列判据（Hall、紧集） |
| PINNED_SELECTION_PROOF | 06.02.01 | 选列充分性（S3/S4）的两条证明 |
| PINNED_SPLITTING_DP | 06.02.02、06.02.03 | 前缀判据、DP 与最大末项压缩 |
| PINNED_MAX_MINOR_GCD | 06.02.03 | $D_{\det}$ 的商环公式 |
| PINNED_WITNESS | 06.03.01 | 见证构造四步（FIND ∈ FP 定性） |
| PINNED_HYPERPLANE_RESTRICTION | 06.03.01 | 超平面因子计数引理 |
| PINNED_BIT_CLOSURE | 06.03.03 | 判定器定性位界、跨轮高度 |
| PINNED_END_TO_END_COMPLEXITY | 06.03.03、06.03.04 | 三层计数、DEC/OPT/FIND 定理 |
| PINNED_MAIN_THEOREM | 06.03.04 | 主定理陈述与状态 |
| PINNED_FORMAL | 06.01.01 | 截断核链、坐标恢复（G6） |
| Lean `Pinned*.lean`（14 模块） | `lean/Q1/Section06/...` | 分模块 port，见 §3 |

## 2. 逐 Result 状态

| Result | 纸面 | Lean | 备注 |
|---|---|---|---|
| 06.01.01 | conditional（G3 配对步待补；G1 引用） | 辅助引理（`kernel_le_of_preimage`、`outputInjection_*`） | G3/G4/G6 已迁；G3 配对步待补 |
| 06.01.02 | conditional（H1 待补；H3 已补） | `sectionDimension` | 迁移 GEOMETRY_CLOSURE §2–3 |
| 06.02.01 | 完整（Rado 引用；S3/S4 条件已补） | `PinnedTightSets` | 迁移 SELECTION_PROOF 的关联簇证明 |
| 06.02.02 | 完整（G1 已补） | `PinnedPrefix`、`PinnedPrefixColumns` | 迁移 SPLITTING_DP 的前缀充分性 |
| 06.02.03 | conditional（D_det 有限点已证；无穷远/接口待核） | DP 压缩骨架 | 迁移 MAX_MINOR_GCD 的商环公式 |
| 06.03.01 | conditional（见证四步待补） | `PinnedOrder`、`SlotMinimum` | 迁移 WITNESS §FIND ∈ FP、HYPERPLANE 引理 |
| 06.03.02 | 完整 | `OrderConvention` | 仅需核对与 06.03.01 的接口 |
| 06.03.03 | 定性 73A 已迁（待复核）；定量 $n^{17}$ 待补 | `bitBudget` | 迁移 BIT_CLOSURE 的判定器引理 |
| 06.03.04 | 状态已同步（仅见证待复核与定量） | `truncateSlotMinimum` | 按迁移结果更新 candidate/conditional |

## 3. Lean 与文档对应

- 每个 Result 的 Lean 目录为 `lean/Q1/Section06_Kronecker/SubsectionYY/.../RXX_YY_ZZ_名称/`；
  `Main.lean` 只做接口，未完成项写 `TODO_LEAN.md`。
- 旧仓库 14 个 `Pinned*` 模块按 Result 拆分 port；迁移一个 Result 的纸面证明时，
  同步更新其 `TODO_LEAN.md` 与 `lean/docs/results.json` 的 `claims`/`missing`。
- 文档 §3.2 的 Lean 表必须与实际声明一致；纸面已迁但 Lean 未迁的项写“本条缺口，见 4.2”。

## 4. 迁移规则

1. 只在既有 Result 内补内容；确需新 Result 时先定编号并同步索引、`results.json`、`DEPENDENCY_AUDIT.md`。
2. 源证明按本仓库记号重写，不保留外部仓库路径或 `PINNED_*` 链接。
3. 每迁一条：跑 `scripts/check_docs.py`、`check_structure.py`、`check_dependency_closure.py`；
   只提交本 Result 的文档（避免与并行 Lean 改动混在一起）。
4. 纸面状态与 Lean 状态分开记；不得因纸面已补而改 Lean 覆盖。

## 5. ChatGPT 复核意见（2026-12-04，部分）

- **G3**：Lagrange 行空间等式成立；零化配对需要与频率无关的共同同构
  $\rho(\mathcal O_2(tI-A)^{-1})\cong\ker P(t)$，未证；$m_0=0$ 需 $\kappa=\dim\mathcal O_2-d_3$（已由 06.01.01 的 (ii) 补）；相邻差分顺序已按“较小阈值减较大阈值”改写。G3 仍为条件性。
- **H1**：限制铅笔只含右块成立；但由两个截面满射到同一个丛态射还需乘法交换图与求值正合列，原稿未写出。H1 仍为缺口。
- **H3**：核心推导成立；已把“$K$ 上乘法单射”改为“$F$ 上乘法单射，对偶得 $W\to U$ 满射”。
- **S3/S4**：维数论证成立；已补“$B$ 的列处处独立 $\Rightarrow W_\lambda=\sum_{j\in B}\mathrm{ev}_\lambda(V_j)$ 且 $\dim W_\lambda=|B|$”。
- **D_det**：有限点商环恒等式成立；无穷远截断需 $B\ge\max_i\nu_i$（本文取 $B=A+1$）；DP 使用的 $D(e)=\deg S_e$ 饱和化接口未证。06.02.03 降为 conditional。
- **见证四步**：一般判定器需对任意有理基子空间成立；超平面因子计数还需统一证书 $P$ 的非零性与 $\deg P\le 2D_*$；限缩后的位界/统一高度待补。06.03.01 保持 conditional。
- **引理 73A**：ChatGPT 回复在 §6.2 处中断，未返回意见；保持“待复核”。

