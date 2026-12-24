import Q1.Observer.Optimization.Definitions

namespace Q1.Observer.Optimization

open Matrix
open Q1.Observer.Model
open Q1.LinearAlgebra.RowCore

/--
01.02.02.7 规定行模型的最小可行行数等于最小观测器阶。

纸面：假设 $\operatorname{rank}L_0=r_0$，则 $\operatorname{OPT}(A,C,L_0)=\operatorname{MINDEC}(A,C,L_0)$。
形式化约定：`D` 为 $(A,C,L_0)$，`hrank0 : D.L0.rank = r0`；`OPT`、`MINDEC` 取值于 `WithTop ℕ`，`⊤` 表示 $+\infty$。
覆盖：仅规定行模型；不含其他模型与复杂度。
-/
abbrev OPT_eq_MINDEC_statement : Prop :=
  ∀ {n p r0 : ℕ} (D : SystemData n p r0)
    (hrank0 : D.L0.rank = r0),
    OPT D = MINDEC D

/--
01.02.02.8 OPT+FIND 框架在有限最优值处的正确性。

纸面：若 $\operatorname{rank}L_0=r_0$ 且 $q=\operatorname{OPT}<+\infty$，则 $q$ 处每个可行 $R$ 都是最优解，并且 $(q,R)$ 是 MINFIND 的解。
形式化约定：`MINFIND D` 是存在性命题 `∃ q R, FIND_min D q R`，不是返回 $(q,R)$ 的构造规格；`FIND_min D q R` 表达 $(q,R)$ 为最优解的关系。
覆盖：只覆盖有限最优值分支；无解分支见 `OPT_FIND_correct_top_statement`。构造算法的输出符号不在本声明内。
-/
abbrev OPT_FIND_correct_statement : Prop :=
  ∀ {n p r0 : ℕ} (D : SystemData n p r0)
    (hrank0 : D.L0.rank = r0) (q : ℕ) (hopt : OPT D = (q : WithTop ℕ)),
    (∀ R : Matrix (Fin (q - r0)) (Fin n) ℝ,
      ValidRowBlock D q R → FIND_min D q R) ∧ MINFIND D

/--
01.02.02.8 OPT+FIND 框架在无解分支的正确性。

纸面：若 $\operatorname{rank}L_0=r_0$ 且 $\operatorname{OPT}=+\infty$，则对所有 $q$ 都不存在可行设计，MINFIND 输出 $(+\infty,\bot)$。
形式化约定：Lean 只断言 `¬ ∃ q R, ValidRowBlock D q R`；没有把输出 $(+\infty,\bot)$ 编码成数据。
覆盖：只覆盖无可行解；不包含输出符号或算法。
-/
abbrev OPT_FIND_correct_top_statement : Prop :=
  ∀ {n p r0 : ℕ} (D : SystemData n p r0)
    (_hrank0 : D.L0.rank = r0) (hopt : OPT D = ⊤),
    ¬ ∃ q R, ValidRowBlock D q R

/-- R3. 保留全部固定行，按秩增量从原自由行中选取互异行。 -/
abbrev select_validRows_statement : Prop :=
  ∀ {n p r0 r : ℕ} (D : SystemData n p r0) (R : Matrix (Fin r) (Fin n) ℝ),
    ValidRows D r R →
    let d := (Matrix.fromRows D.L0 R).rank - D.L0.rank
    ∃ e : Fin d ↪ Fin r,
      rowSpace (Matrix.fromRows D.L0 (R.submatrix e id)) = rowSpace (Matrix.fromRows D.L0 R) ∧
      ValidRows D d (R.submatrix e id)

end Q1.Observer.Optimization
