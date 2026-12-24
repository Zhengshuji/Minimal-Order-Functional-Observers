import Q1.Observer.Model.Definitions

namespace Q1.Observer.Model

open Matrix
open Q1.LinearAlgebra.RowCore

/--
01.01.01.2 代数条件 $(5a)$ 的复化等价形式。

纸面：$L$ 满足 $(5a)$ 等价于复化后的 $[LA;L;CA;C]$ 与 $[L;CA;C]$ 行秩相同（见 §3.2 的定义）。
形式化约定：$C,A,L$ 为实矩阵，`qType` 是 $L$ 的任意有限行指标；`rawAlgebraic` 作用在复化后的矩阵上，`complexify` 为逐项实嵌入。
覆盖：仅 $(5a)$；不含谱条件 $(5b)$。
-/
abbrev rankConditionA_iff_complex_statement : Prop :=
  ∀ {p n : ℕ} {qType : Type*} [Fintype qType]
    (C : Matrix (Fin p) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (L : Matrix qType (Fin n) ℝ),
    rankConditionA C A L ↔
      rawAlgebraic (complexify C) (complexify C * complexify A)
        (complexify L) (complexify L * complexify A)

/--
01.01.01.2 谱条件 $(5b)$ 的复化等价形式。

纸面：$L$ 满足 $(5b)$ 等价于对所有复频率 $\lambda$，复化后的 $[\lambda L-LA;CA;C]$ 与 $[L;CA;C]$ 行秩相同。
形式化约定：`rawSpectral` 接收复化后的矩阵；实矩阵通过 `complexify` 进入复域。
覆盖：仅 $(5b)$；不含代数条件 $(5a)$。
-/
abbrev rankConditionB_iff_complex_statement : Prop :=
  ∀ {p n : ℕ} {qType : Type*} [Fintype qType]
    (C : Matrix (Fin p) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (L : Matrix qType (Fin n) ℝ),
    rankConditionB C A L ↔
      rawSpectral (complexify C) (complexify C * complexify A)
        (complexify L) (complexify L * complexify A)

/-- R1. 更换行生成族同时保持两条秩条件。 -/
abbrev rankConditions_congr_of_rowSpace_eq_statement : Prop :=
  ∀ {p n : ℕ} {qType qType' : Type*}
    [Fintype qType] [Fintype qType']
    (C : Matrix (Fin p) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    {L : Matrix qType (Fin n) ℝ} {L' : Matrix qType' (Fin n) ℝ}
    (hL : rowSpace L = rowSpace L'),
    (rankConditionA C A L ∧ rankConditionB C A L) ↔
      (rankConditionA C A L' ∧ rankConditionB C A L')

end Q1.Observer.Model

namespace Q1.Observer.Model

open Matrix
open Q1.LinearAlgebra.RowCore

/--
01.01.01.7 功能可观测性给出满足两条秩条件的行块扩充。

纸面：若 $n\ge1$ 且 $\operatorname{row}L_0\subseteq\mathcal O_C$，则存在 $R$ 使 $L=[L_0;R]$ 满足 $(5a)(5b)$，且 $\operatorname{row}L=\mathcal O_C$，自由行数取 $n_0-\operatorname{rank}L_0$（$n_0=\dim\mathcal O_C$）。
形式化约定：`D` 为 $(A,C,L_0)$，$n_0$ 为 `observableDim D.A D.C`，`Matrix.fromRows D.L0 R` 表示 $[L_0;R]$。
覆盖：同时声明行空间等式与两条秩条件；不要求 $\operatorname{rank}L_0=r_0$。
-/
abbrev exists_validRowBlock_of_functionalObservable_statement : Prop :=
  ∀ {n p r0 : ℕ}
    (D : SystemData n p r0) (hn : 1 ≤ n) (hobs : functionalObservable D),
    ∃ R : Matrix (Fin (observableDim D.A D.C - D.L0.rank)) (Fin n) ℝ,
      rowSpace (Matrix.fromRows D.L0 R) = observableRowSpace D.A D.C ∧
        rankConditionA D.C D.A (Matrix.fromRows D.L0 R) ∧
          rankConditionB D.C D.A (Matrix.fromRows D.L0 R)

/--
01.01.01.7 功能可观测性保证存在自由行块（可行性版本）。

纸面：存在 $R$ 使 $n_0-\operatorname{rank}L_0$ 个自由行的设计可行。
形式化约定：`FeasibleFree D r` 表示存在 $r$ 行的 $R$ 满足两条秩条件；$n_0$ 为 `observableDim D.A D.C`。
覆盖：只断言存在性；不含行空间等式（该等式见 `exists_validRowBlock_of_functionalObservable_statement`）。
-/
abbrev exists_feasibleFree_of_functionalObservable_statement : Prop :=
  ∀ {n p r0 : ℕ}
    (D : SystemData n p r0) (hn : 1 ≤ n) (hobs : functionalObservable D),
    FeasibleFree D (observableDim D.A D.C - D.L0.rank)

/--
01.01.01.7 功能可观测性保证总行数 $r_0+n_0-\operatorname{rank}L_0$ 可行。

纸面：令 $q=r_0+n_0-\operatorname{rank}L_0$，则存在总行数为 $q$ 的可行设计。
形式化约定：`Feasible D q` 由 $q\ge r_0$ 与 `FeasibleFree D (q-r0)` 定义；自然数减法在 $q<r_0$ 时截断为零。
覆盖：只断言可行性；不含行空间等式。
-/
abbrev exists_feasible_of_functionalObservable_statement : Prop :=
  ∀ {n p r0 : ℕ}
    (D : SystemData n p r0) (hn : 1 ≤ n) (hobs : functionalObservable D),
    Feasible D (r0 + observableDim D.A D.C - D.L0.rank)

/--
01.01.01.8 观测器阶不超过行数。

纸面：对任意可行设计 $L\in\mathbb R^{q\times n}$，有 $\operatorname{ord}(L)\le q$。
形式化约定：Lean 对任意实矩阵 $L$（不要求可行）断言 `ord L ≤ q`，其中 `ord L = L.rank`；因此是纸面断言的加强。
覆盖：只涉及阶与行数的比较，不含可行性。
-/
abbrev ord_le_rowCount_statement : Prop :=
  ∀ {q n : ℕ} (L : Matrix (Fin q) (Fin n) ℝ),
    ord L ≤ q

/--
01.01.01.8 阶等于行数的充要条件。

纸面：$\operatorname{ord}(L)=q$ 当且仅当 $\operatorname{rank}L=q$。
形式化约定：Lean 对任意实矩阵 $L$（不要求可行）陈述；`ord L = L.rank`。
覆盖：只比较阶与行数，不涉及可行集。
-/
abbrev ord_eq_rowCount_iff_statement : Prop :=
  ∀ {q n : ℕ} (L : Matrix (Fin q) (Fin n) ℝ),
    ord L = q ↔ L.rank = q

end Q1.Observer.Model
