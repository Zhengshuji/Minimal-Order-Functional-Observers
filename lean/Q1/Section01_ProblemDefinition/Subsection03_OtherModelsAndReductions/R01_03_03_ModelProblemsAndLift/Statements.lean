import Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.R01_03_03_ModelProblemsAndLift.Definitions

namespace Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.ModelProblemsAndLift

open Matrix
open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel
open Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.ProblemDecomposition
open Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.OtherModels
open Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.ModelRelationsAndReductions

/--
01.03.03.5 模型原生最小可行行数等于模型原生最小阶。

纸面：在模型 $\mu$ 的对应条件成立且 $\operatorname{rank}L_0=r_0$ 时，$\operatorname{OPT}^{\mu}=\operatorname{MINDEC}^{\mu}$。
形式化约定：Lean 只显式假设 `hL0 : D.L0.rank = r0`；$\mu=\mathsf{io}$ 时原文还列出的 $\operatorname{rank}C=p$ 与 $\operatorname{rank}[C;L_0]=p+r_0$ 没有作为假设出现。需要人工确认这两个条件在此等式中是否可去除，或应由其他定理提供。
覆盖：三个模型的 `OPT_mu` 与 `MINDEC_mu`；不含 frontEnd 值公式。
-/
abbrev OPT_mu_eq_MINDEC_mu_statement : Prop :=
  ∀ {n p r0 : ℕ} (μ : Mod) (D : SystemData n p r0)
    (hL0 : D.L0.rank = r0),
    OPT_mu μ D = MINDEC_mu μ D

/--
01.03.03.5 模型 MINDEC 的前端公式（通用 $\mu$）。

纸面：在对应模型条件成立且 $\operatorname{rank}L_0=r_0$ 时，$\operatorname{MINDEC}(\Phi_\mu(A,C,L_0))=\operatorname{MINDEC}^{\mu}(A,C,L_0)+\delta_\mu$。
形式化约定：`frontEnd μ D` 返回 $(r_0',D')$，`.2` 是变换后的数据；`qMin` 为最小可行行数；`delta μ p` 为行数偏移（$\mu=\mathsf{io}$ 时为 $p$，其余为 0）。假设 `hC,hL0,hCL` 对应三条秩条件。
覆盖：只给前端最小行数公式；不含 OPT 公式。
-/
abbrev MINDEC_mu_frontEnd_statement : Prop :=
  ∀ {n p r0 : ℕ} (μ : Mod) (D : SystemData n p r0)
    (hC : D.C.rank = p) (hL0 : D.L0.rank = r0)
    (hCL : (Matrix.fromRows D.C D.L0).rank = p + r0),
    qMin (frontEnd μ D).2 = MINDEC_mu μ D + delta μ p

/--
01.03.03.5 规定行模型的前端 MINDEC 公式。

纸面：$\mu=\mathsf{slot}$ 时 $\Phi$ 为恒等、$\delta=0$；原文在模型条件与 $\operatorname{rank}L_0=r_0$ 下给出 $\operatorname{MINDEC}(\Phi_\mu(A,C,L_0))=\operatorname{MINDEC}^{\mu}(A,C,L_0)$。
形式化约定：Lean 的声明没有假设 $\operatorname{rank}L_0=r_0$，直接断言 `qMin (frontEnd .slot D).2 = MINDEC_mu .slot D + 0`，比纸面条件更宽。
覆盖：仅 slot 分支。
-/
abbrev MINDEC_mu_frontEnd_slot_statement : Prop :=
  ∀ {n p r0 : ℕ} (D : SystemData n p r0),
    qMin (frontEnd .slot D).2 = MINDEC_mu .slot D + delta .slot p

/--
01.03.03.5 行满秩模型的前端 MINDEC 公式。

纸面：$\mu=\mathsf{full}$ 时 $\Phi$ 为恒等、$\delta=0$；在 $\operatorname{rank}L_0=r_0$ 时 $\operatorname{MINDEC}(\Phi_\mu(A,C,L_0))=\operatorname{MINDEC}^{\mu}(A,C,L_0)$。
形式化约定：Lean 带假设 `hL0 : D.L0.rank = r0`，结论为 `qMin (frontEnd .full D).2 = MINDEC_mu .full D + 0`。
覆盖：仅 full 分支。
-/
abbrev MINDEC_mu_frontEnd_full_statement : Prop :=
  ∀ {n p r0 : ℕ} (D : SystemData n p r0)
    (hL0 : D.L0.rank = r0),
    qMin (frontEnd .full D).2 = MINDEC_mu .full D + delta .full p

/--
01.03.03.5 输出独立模型的前端 MINDEC 公式。

纸面：$\mu=\mathsf{io}$ 时 $\Phi_\mu(A,C,L_0)=(A,C,[L_0;C])$、$\delta_\mu=p$；在三条秩条件下 $\operatorname{MINDEC}(\Phi_\mu(A,C,L_0))=\operatorname{MINDEC}^{\mu}(A,C,L_0)+p$。
形式化约定：`hC : D.C.rank = p`、`hL0 : D.L0.rank = r0`、`hCL : rank[C;L0]=p+r0`；`frontEnd .io D` 使用 `stackData D`。
覆盖：仅 io 分支。
-/
abbrev MINDEC_mu_frontEnd_io_statement : Prop :=
  ∀ {n p r0 : ℕ} (D : SystemData n p r0)
    (hC : D.C.rank = p) (_hL0 : D.L0.rank = r0)
    (hCL : (Matrix.fromRows D.C D.L0).rank = p + r0),
    qMin (frontEnd .io D).2 = MINDEC_mu .io D + delta .io p

/--
01.03.03.5 模型 OPT 的前端公式（通用 $\mu$）。

纸面：在对应模型条件成立且 $\operatorname{rank}L_0=r_0$ 时，$\operatorname{OPT}(\Phi_\mu(A,C,L_0))=\operatorname{OPT}^{\mu}(A,C,L_0)+\delta_\mu$。
形式化约定：假设 `hC,hL0,hCL`；`OPT` 的值为 `WithTop ℕ`，`delta μ p` 为行数偏移。
覆盖：只给前端 OPT 公式；不含 MINDEC 公式。
-/
abbrev OPT_mu_frontEnd_statement : Prop :=
  ∀ {n p r0 : ℕ} (μ : Mod) (D : SystemData n p r0)
    (hC : D.C.rank = p) (hL0 : D.L0.rank = r0)
    (hCL : (Matrix.fromRows D.C D.L0).rank = p + r0),
    OPT (frontEnd μ D).2 = OPT_mu μ D + delta μ p

/--
01.03.03.5 规定行模型的前端 OPT 公式。

纸面：$\mu=\mathsf{slot}$ 时 $\Phi$ 为恒等、$\delta=0$。
形式化约定：Lean 带 `hL0 : D.L0.rank = r0`，结论为 `OPT (frontEnd .slot D).2 = OPT_mu .slot D + 0`。
覆盖：仅 slot 分支。
-/
abbrev OPT_mu_frontEnd_slot_statement : Prop :=
  ∀ {n p r0 : ℕ} (D : SystemData n p r0)
    (hL0 : D.L0.rank = r0),
    OPT (frontEnd .slot D).2 = OPT_mu .slot D + delta .slot p

/--
01.03.03.5 行满秩模型的前端 OPT 公式。

纸面：$\mu=\mathsf{full}$ 时 $\Phi$ 为恒等、$\delta=0$；在 $\operatorname{rank}L_0=r_0$ 下成立。
形式化约定：Lean 带 `hL0 : D.L0.rank = r0`，结论为 `OPT (frontEnd .full D).2 = OPT_mu .full D + 0`。
覆盖：仅 full 分支。
-/
abbrev OPT_mu_frontEnd_full_statement : Prop :=
  ∀ {n p r0 : ℕ} (D : SystemData n p r0)
    (hL0 : D.L0.rank = r0),
    OPT (frontEnd .full D).2 = OPT_mu .full D + delta .full p

/--
01.03.03.5 输出独立模型的前端 OPT 公式。

纸面：$\mu=\mathsf{io}$ 时 $\Phi_\mu(A,C,L_0)=(A,C,[L_0;C])$、$\delta_\mu=p$；在三条秩条件下成立。
形式化约定：`hC,hL0,hCL` 是显式假设；`frontEnd .io D` 使用 `stackData D`。
覆盖：仅 io 分支。
-/
abbrev OPT_mu_frontEnd_io_statement : Prop :=
  ∀ {n p r0 : ℕ} (D : SystemData n p r0)
    (hC : D.C.rank = p) (hL0 : D.L0.rank = r0)
    (hCL : (Matrix.fromRows D.C D.L0).rank = p + r0),
    OPT (frontEnd .io D).2 = OPT_mu .io D + delta .io p

/--
01.03.03.6 OPT+FIND 框架的模型提升。

纸面：在模型条件成立且 $\operatorname{rank}L_0=r_0$ 时，若 $q^*=\operatorname{OPT}^{\mu}<+\infty$，则 $q^*$ 处所有可行 $R$ 都是最优解且 $(q^*,R)$ 是 $\operatorname{MINFIND}^{\mu}$ 的解；若 $q^*=+\infty$ 则无可行解。
形式化约定：Lean 只假设 `hL0 : rank L0 = r0`；$\mu=\mathsf{io}$ 时原文的 $\operatorname{rank}C=p$ 与 $\operatorname{rank}[C;L_0]=p+r_0$ 未显式列出。`MINFIND_mu` 是存在性命题 `∃ q R, FIND_min_mu μ D q R`，不是返回 $(q,R)$ 的构造规格。
覆盖：模型原生最优构造的存在性与正确性；不含前端公式、复杂度或实际算法。
-/
abbrev OPT_FIND_mu_correct_statement : Prop :=
  ∀ {n p r0 : ℕ} (μ : Mod) (D : SystemData n p r0)
    (hL0 : D.L0.rank = r0),
    (∀ q : ℕ, OPT_mu μ D = (q : WithTop ℕ) →
      (∃ R : Matrix (Fin (q - r0)) (Fin n) ℝ, R ∈ ModelFIND μ D q) ∧
      (∀ R : Matrix (Fin (q - r0)) (Fin n) ℝ, R ∈ ModelFIND μ D q →
        FIND_min_mu μ D q R ∧
          ord (Matrix.fromRows D.L0 R) = q)) ∧
    (OPT_mu μ D = ⊤ →
      ∀ q : ℕ, ¬ ∃ R : Matrix (Fin (q - r0)) (Fin n) ℝ,
        R ∈ ModelFIND μ D q)

end Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.ModelProblemsAndLift
