import Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.R01_03_01_OtherModels.Definitions

namespace Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.OtherModels

open Matrix
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel

/--
01.03.01.3 全自由模型的秩零分支。

纸面：全自由模型中 $0\in\mathcal Q_{\mathrm{feas}}$ 且 $q_{\min}=0$。
形式化约定：`fullFreeData A C` 取 $r_0=0$、$L_0=0$；Lean 只断言 `FeasibleModel .full (fullFreeData A C) 0`（存在 $r=0$ 的可行自由行块），不单独给出 $q_{\min}=0$ 的等式。
覆盖：存在性/可行性；$q_{\min}=0$ 的等式未在本声明中列出，需由最小行数定义另行推出。
-/
abbrev fullFree_rankZero_statement : Prop :=
  ∀ {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ),
    FeasibleModel .full (fullFreeData A C) 0

end Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.OtherModels

namespace Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.OtherModels

open Matrix
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel

/--
01.03.01.5 行满秩模型的必要条件。

纸面：$R\in\mathcal F_q^{\mathrm{full}}\Rightarrow\operatorname{rank}L_0=r_0$ 且 $q\le n$。
形式化约定：`ModelValid .full D r R` 表示 $r$ 行自由块满足两条秩条件且 $\operatorname{rank}L=r_0+r$；结论用 $r_0+r\le n$ 表达 $q\le n$。
覆盖：仅必要条件；不涉及充分性或构造。
-/
abbrev rowFullRank_necessary_statement : Prop :=
  ∀ {n p r0 : ℕ} (D : SystemData n p r0) {r : ℕ}
    {R : Matrix (Fin r) (Fin n) ℝ} (h : ModelValid .full D r R),
    D.L0.rank = r0 ∧ r0 + r ≤ n

/--
01.03.01.7 输出独立模型的必要条件。

纸面：$R\in\mathcal F_q^{\mathrm{io}}\Rightarrow\operatorname{rank}L_0=r_0$，$\operatorname{rank}[C;L_0]=\operatorname{rank}C+r_0$，$q\le n-\operatorname{rank}C$，$\operatorname{rank}L=q$。
形式化约定：自由行数为 $r$ 时 $q=r_0+r$；结论写成 `(fromRows D.C D.L0).rank = D.C.rank + r0`、`r0+r ≤ n - D.C.rank`、`(fromRows D.L0 R).rank = r0+r`。
覆盖：仅必要条件；不涉及存在性或构造。
-/
abbrev outputIndependent_necessary_statement : Prop :=
  ∀ {n p r0 : ℕ} (D : SystemData n p r0) {r : ℕ}
    {R : Matrix (Fin r) (Fin n) ℝ} (h : ModelValid .io D r R),
    D.L0.rank = r0 ∧
      (Matrix.fromRows D.C D.L0).rank = D.C.rank + r0 ∧
      r0 + r ≤ n - D.C.rank ∧
      (Matrix.fromRows D.L0 R).rank = r0 + r

/--
01.03.01.8 $C$ 行满秩时输出独立模型的加强必要条件。

纸面：设 $\operatorname{rank}C=p$，若 $R\in\mathcal F_q^{\mathrm{io}}$，则 $\operatorname{rank}[C;L_0]=p+r_0$，$q\le n-p$，$\operatorname{rank}L=q$，$\operatorname{row}L_0\cap\operatorname{row}C=\{0\}$；特别地 $L_0$ 与 $L$ 均行满秩。
形式化约定：以 `hC : D.C.rank = p` 代入；结论含 `D.L0.rank = r0` 与 `(fromRows D.L0 R).rank = r0+r`，并给出 `rowSpace D.L0 ⊓ rowSpace D.C = ⊥`。
覆盖：仅必要条件；不含构造。
-/
abbrev outputIndependent_necessary_of_rankC_statement : Prop :=
  ∀ {n p r0 : ℕ} (D : SystemData n p r0) {r : ℕ}
    {R : Matrix (Fin r) (Fin n) ℝ} (hC : D.C.rank = p)
    (h : ModelValid .io D r R),
    (Matrix.fromRows D.C D.L0).rank = p + r0 ∧
      r0 + r ≤ n - p ∧
      (Matrix.fromRows D.L0 R).rank = r0 + r ∧
      rowSpace D.L0 ⊓ rowSpace D.C = ⊥ ∧
      D.L0.rank = r0

end Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.OtherModels
