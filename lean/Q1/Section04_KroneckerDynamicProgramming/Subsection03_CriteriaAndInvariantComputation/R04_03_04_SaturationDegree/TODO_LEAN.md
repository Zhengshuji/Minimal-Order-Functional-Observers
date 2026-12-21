# 04.03.04 — Lean 迁移 TODO

- 状态：**partial**。
- 已形式化：
  - `PolynomialRankProfile` 的求值图、秩轮廓与函数子式接口；
  - `rightBlockSectionEval`、`rightBlockSectionReciprocal` 与 `rightBlockSection_chart_overlap`；
  - `QuotientRank` 的有限维模截断秩代数核心；
  - 新增 `MinorGcd`：`maxMinorGcd`、`maxMinorGcd_dvd`、`maxMinorGcd_eq_zero_iff`、`maxMinorGcd_zero_eq_one`、`maxMinorGcd_ne_zero_of_eval_rank_eq`，以及 `infinityVanishingOrder` 与 `infinityVanishingOrder_eq_zero_iff`；
  - 新增 `FiniteChartRank` 与 `SectionChartRank`：有限图/无穷远图最大秩与 normal rank 的等式，允许截面框架上的 Claim 3.4，以及从正常秩矩阵选取分数域上独立列（Definition 3.5 坐标模型）；
  - 行列式因子的整除链 `maxMinorGcd_dvd_succ` 与次数界 `maxMinorGcd_natDegree_le`；
  - `QuotientRank` 的对角截断秩公式 `finrank_diagonal_X_pow_range_mod` 与 `infinityTruncation_diagonal`；
  - `maxMinorGcd_diagonal_associated`、`infinityVanishingOrder_diagonal`、`natDegree_eq_of_associated`，以及左端用 `infinityVanishingOrder` 表述的 `infinityTruncation_diagonal_vanishingOrder`；
  - 对角 Smith 情形下的商环秩公式 `quotientRankFormula_diagonal`；
  - 按 $\Delta_i/\Delta_{i-1}$ 定义的 `smithInvariant` 及其关系式、次数界 `smithInvariant_natDegree_le`。
- 尚未形式化：
  - Proposition 3.3 两张多项式图的可计算构造与位界；
  - Claim 3.4 与 04.03.01 的线丛/向量丛截面模型桥接（坐标模型中的允许截面框架版本已证明）；
  - Definition 3.5 的线丛框架解释，以及 `maxMinorGcd` 与 Smith 不变因子分解的等价；
  - Claim 3.8 中 Smith 不变因子的次数界（已有行列式因子次数界，尚缺 Smith 标准形与乘积转写）；Claim 3.9 商环秩主公式的 Smith 特化；Claim 3.10 的一般矩阵局部 Smith 约化与无穷远消没阶桥接（对角情形已给出）；
  - Definition 3.11 挠层、Claim 3.12 挠层长度公式与 Proposition 3.13 饱和化次数公式。
