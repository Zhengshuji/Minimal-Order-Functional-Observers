# TODO_LEAN：03.02.01 固定阶判定与多项式时间上界

**当前状态**：`fixed_order_charts_iff` 已合并零秩与正秩。每个正秩图卡的单位主元、规定行和自由行须共用一个坐标矩阵，已由一个增广秩测试消去。待完成的是显式多项式编码及位账本。

## 可检查的 Lean 目标

下面的临时草图先验收索引、矩阵与多项式评价接口。目标 3 的 `P` 是待构造对象。目标 4 专门规定输入变量个数。

~~~lean
import Q1.All

set_option autoImplicit false

open Matrix
open Q1.Section03_ParametricComplexity.Subsection02_FixedOrder.PivotChart
open Q1.Section02_FeasibilityCertificates.Subsection01_RankConsistency.RankConsistency
open Q1.Section02_FeasibilityCertificates.Subsection01_RankConsistency.RankConsistency.Claim8SumSquares
open Q1.Section02_FeasibilityCertificates.Subsection01_RankConsistency.RankConsistency.Claim8ElemSymm

namespace ChartCostDraft
abbrev BlockVar (q ω : ℕ) := (Fin q × Fin ω) ⊕ (Fin q × Fin ω)
abbrev ChartVar (q ω : ℕ) := BlockVar q ω ⊕ Fin (2 * ω)

-- 1. card_equationIndex  (含单位主元的行数)
#check (fun (r₀ r k ω d : ℕ) =>
  Fintype.card (EquationIndex r₀ r k ω (Fin d)) = ω * ω + r₀ * k + r₀ * k + r * d)

-- 2. rank_test_iff_finite_elemSymm
#check (fun {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ) =>
  (augment M c).rank = M.rank ↔
    ∃ s ≤ n, 0 < elemSymm M s ∧ elemSymmGen (augment M c) (s + 1) = 0)

-- 3. chart_coeff_eval  (P 的构造与高度另证)
#check (fun {r₀ r q k ω d : ℕ} (e : Fin r₀ ⊕ Fin r ≃ Fin q) (j : Fin ω → Fin k)
    (D : Matrix (Fin d) (Fin k ⊕ Fin k) ℚ)
    (P : Matrix (EquationIndex r₀ r k ω (Fin d)) (Fin ω × Fin k)
      (MvPolynomial (BlockVar q ω) ℚ))
    (X G : Matrix (Fin q) (Fin ω) ℝ) =>
  ∀ a u, MvPolynomial.eval₂ (algebraMap ℚ ℝ)
    (fun z => Sum.elim (fun v => X v.1 v.2) (fun v => G v.1 v.2) z) (P a u) =
    chartMatrix e j X G (D.map (algebraMap ℚ ℝ)) a u)

-- 4. card_chart_variables
#check (fun (q ω : ℕ) => Fintype.card (ChartVar q ω) = 2 * q * ω + 2 * ω)
end ChartCostDraft
~~~

## 已完成（2026-12-06）

- 目标 1 的方程索引计数：`card_equationIndex`（`EquationIndex` 的基数为 $\omega^2+r_0k+r_0k+r d$）。
- 目标 4 的图卡变量计数：`BlockVar`、`ChartVar`、`card_blockVar`、`card_chartVar`（基数为 $2q\omega$、$2q\omega+2\omega$）。
- 目标 2 已由 `rank_test_iff_finite_elemSymm` 完成（用 02.01.01 的 `elemSymmGen` 判据）。
- 目标 3 的公开接口已完成：`chartMatrix_mulVec_eq_chartLhs`。
- 目标 3 仍未完成的部分：把 `P` 的单项公式按四个行索引分支展开为 `MvPolynomial`，并给出实际 `D`（Cramer 核基/零化子）和高度账本；不是矩阵代数恒等式。
- 尝试记录（2026-12-06）：直接定义 `chartPoly` 后，`eval₂` 的每个行分支需要先把 `chartMatrix a u` 写成 `chartLhs (Pi.single u 1) a`，再化简 `X * B`（`B = Pi.single u 1`）的单点列；当前 `simp [chartLhs, Matrix.mulVec_single_one]` 在四个分支都留下未闭合目标。两条条目引理均已完成：`chartMatrix_entry_eq_chartLhs_single`、`mul_single_apply`。重试 `chartPoly` 时，pivot/固定行三个分支已过，`D` 加权分支仍卡在把 `Σ_x D(inl x) * (X*B)(i,x) + Σ_x D(inr x)*(G*B)(i,x)` 用 `mul_single_apply` 收缩为 `D(inl u.2)*X(i,u.1)+D(inr u.2)*G(i,u.1)`；下一步需先补这两个求和收缩引理。

## 实施顺序

1. **索引与秩析取**。目标 1 与 4 用 `Fintype.card_sum`、`Fintype.card_prod`、`Fintype.card_fin`，再用 `ring` 化简。目标 2 同时用 `elemSymm_pos_iff_rank_ge` 和 `elemSymmGen_eq_zero_iff_rank_lt`。增广矩阵列为 `Fin n ⊕ Fin 1`，用 `Claim8ElemSymm` 的一般版。证明接一列只增不减的下界，取旧矩阵的列嵌入，调用 `Matrix.rank_submatrix_le`。选择 `s=M.rank` 证明正向。注意 `s=0` 也要进入析取。
2. **显式系数**。复用 `R03_02_01_FixedOrder.ChartLinearSystem.chartLhs` 和 `chartMatrix`。先公开并证明单项公式 `chartMatrix ... a u = chartLhs ... (Pi.single u 1) a`。当前 `chartLinear` 是 private，可把公开引理放在同一文件。随后四个行索引分支分别给出常数、`X` 的变量、`G` 的变量、由 `D` 加权的线性式。用 `eval₂_add`、`eval₂_mul` 和有限求和验证目标 3。给出每个系数的总次数至多 1，再处理矩阵增广与 Gram 的次数。
3. **有理数据与高度**。用 `R02_04_01_RationalBasis.ChartFinal.exists_chart_data_bounded` 取得输入基和高度。当前 `R03_02_01_FixedOrder.PivotChart.exists_rat_rowPair_annihilator` 的选择来自商空间，按存在性使用。改用 Section 02 的有理零空间基构造具体 `D`，证明其零空间是同一个行对空间，再用 `chart_annihilator_rat_real` 扩张到实数。维护 `D`、右端和多项式系数的位长，不沿用推导前的常数作为新系统的高度证明。
4. **总成本**。数清联合系统列数 `ω*k`，秩析取及 Gram 方程用同一 `ChartVar`。把高度、次数、分支计数接到 `R03_01_01` 与本成果的 `ChartCount`，将后端的复杂度写成显式输入。最终规则只对原始合法阶数执行。

## 类型与验收

- 系数域为 `ℚ`，测试点域为 `ℝ`，矩阵束频率为 `ℂ`。有理系数到实数的评价统一用 `algebraMap ℚ ℝ`。只在谱接口用 `algebraMap ℝ ℂ`。
- `chartRankTest` 内部重编号至 `Fin (Fintype.card _)`。先在结构索引上证明项级公式，再用 `Fintype.equivFin` 转回增广秩。用两个独立的 `B` 存在量词会丢失约束的联合性。

~~~bash
cd lean
lake build Q1.Section03_ParametricComplexity.Subsection02_FixedOrder.R03_02_01_FixedOrder.Main
~~~

对新增的系数评价及秩析取声明运行 `#print axioms`。只有同时完成显式构造、位长、系统规模和后端成本接合后，才把本成果登记为完整。
