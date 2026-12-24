import Q1.Observer.Search.Monotonicity.Definitions

namespace Q1.Observer.Search

open Matrix
open Q1.LinearAlgebra.RowCore
open Q1.Observer.Model
open Q1.Observer.Optimization

/--
01.02.03.1 零自由行判据。

纸面：规定行模型下 $\mathrm{DEC}(r_0)$ 为真当且仅当 $L_0$ 满足 $(5a)(5b)$。
形式化约定：`DEC D q` 是 `Feasible D q` 的命题版本；$q=r_0$ 时自由行数 $q-r_0=0$。
覆盖：规定行模型；不含其他模型。
-/
abbrev DEC_zeroFree_statement : Prop :=
  ∀ {n p r0 : ℕ} (D : SystemData n p r0),
    DEC D r0 ↔
      (rankConditionA D.C D.A D.L0 ∧ rankConditionB D.C D.A D.L0)

/--
01.02.03.2 行数单调性（单步）。

纸面：对任意整数 $q\ge r_0$，若 $\mathrm{DEC}(q)$ 则 $\mathrm{DEC}(q+1)$。
形式化约定：$q,r_0$ 为自然数；$q\ge r_0$ 是显式假设 `hq`。
覆盖：只对自然数 $q$，且要求 $q\ge r_0$；整数负行数不在范围内。
-/
abbrev DEC_succ_statement : Prop :=
  ∀ {n p r0 : ℕ} (D : SystemData n p r0) {q : ℕ}
    (hq : r0 ≤ q) (h : DEC D q),
    DEC D (q + 1)

/--
01.02.03.3 行数饱和性。

纸面：若 $q_0\ge r_0$ 且 $\mathrm{DEC}(q_0)$，则对所有 $q\ge q_0$，$\mathrm{DEC}(q)$。
形式化约定：$q_0,q$ 为自然数；`hq0` 与 `hle` 是显式假设。
覆盖：只对自然数；不含 $q_0<r_0$ 的整数窗口。
-/
abbrev DEC_saturation_statement : Prop :=
  ∀ {n p r0 : ℕ} (D : SystemData n p r0) {q0 q : ℕ}
    (hq0 : r0 ≤ q0) (h0 : DEC D q0) (hle : q0 ≤ q),
    DEC D q

/--
01.02.03.4 可行行数集合是上射线（非空分支）。

纸面：若 $\mathcal Q_{\mathrm{feas}}\ne\varnothing$，则 $\mathcal Q_{\mathrm{feas}}=\{q\ge q_{\min}\}$，其中 $q_{\min}$ 为最小可行行数。
形式化约定：`feasibleRowCounts D` 是自然数 $q$ 的集合 $\{q\mid\mathrm{Feasible}\ D\ q\}$；`firstFeasible D h` 是存在性 $h:\exists q,\mathrm{Feasible}\ D\ q$ 的 `Nat.find` 见证。
覆盖：只给非空分支；空分支（$q_{\min}=+\infty$、$\mathcal Q_{\mathrm{feas}}=\varnothing$）不在本声明中。
-/
abbrev slot_feasibleSet_eq_upperRay_statement : Prop :=
  ∀ {n p r0 : ℕ} (D : SystemData n p r0)
    (h : ∃ q, Feasible D q),
    feasibleRowCounts D = Set.Ici (firstFeasible D h)

/--
01.02.03.4 可行行数集合与最小行的上射线表示。

纸面：$\mathcal Q_{\mathrm{feas}}$ 非空时 $q_{\min}\in\mathcal Q_{\mathrm{feas}}$ 且 $\mathcal Q_{\mathrm{feas}}=\{q\ge q_{\min}\}$。
形式化约定：`firstFeasible D h` 是存在性 $h$ 的最小见证；`qMin D = (firstFeasible D h : WithTop ℕ)`。
覆盖：非空分支；不包含空分支。
-/
abbrev slot_feasibleSet_eq_upperRay_qMin_statement : Prop :=
  ∀ {n p r0 : ℕ} (D : SystemData n p r0)
    (h : ∃ q, Feasible D q),
    qMin D = (firstFeasible D h : WithTop ℕ) ∧
      feasibleRowCounts D = Set.Ici (firstFeasible D h)

end Q1.Observer.Search
