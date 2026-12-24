import Architect
import Q1.Observer.Variants.Main
import Q1.Observer.Reductions.Main
import Q1.Observer.Lifting.Internal.ModelOrders

namespace Q1.Observer.Lifting

open Matrix
open Q1.Observer.Model
open Q1.Observer.Optimization
open Q1.Observer.Variants
open Q1.Observer.Reductions

/-- Claim 01.03.03.5：模型条件成立时，模型原生最小阶等于模型原生最小可行行数。 -/
@[blueprint "lift.optimum"
  (title := /-- 01.03.03 §3.5 模型最优阶 -/)
  (statement := /-- 固定块满行秩时，三种模型均满足 $o_\mu=m_\mu$。 -/)
  (proof := /-- 普通模型用选行压缩，其余模型每个见证均满行秩，故阶与行数集合相同。 -/)
  (hasProof := true) (latexEnv := "proposition")]
theorem OPT_mu_eq_MINDEC_mu {n p r0 : ℕ} (μ : Mod) (D : SystemData n p r0)
    (hL0 : D.L0.rank = r0) :
    OPT_mu μ D = MINDEC_mu μ D := by
  -- 01.03.03.5：按 μ 分支，归约到 01.02.02.7 与模型原生定义。
  cases μ with
  | slot => exact OPT_mu_eq_MINDEC_mu_slot D hL0
  | full => exact OPT_mu_eq_MINDEC_mu_full D
  | io => exact OPT_mu_eq_MINDEC_mu_io D

-- 01.03.03.5 · 用原定理检查独立陈述的完整类型。
example : OPT_mu_eq_MINDEC_mu_statement := @OPT_mu_eq_MINDEC_mu

/-- Claim 01.03.03.5：模型原生最小可行行数的前端公式（加法形式）。 -/
@[blueprint "lift.minimum"
  (title := /-- 01.03.03 §3.5 原生最小行数 -/)
  (statement := /-- 若 $\operatorname{rank}C=p,\ \operatorname{rank}L_0=r_0,\ \operatorname{rank}[C;L_0]=p+r_0$，则对任意模型 $\mu$ 有 $q_{\min}(\Phi_\mu)=m_\mu+\delta_\mu$，顶值保持。 -/)
  (proof := /-- 按三种模型分类，分别使用恒等、满秩约束消去和输出堆叠，空解集对应空解集。 -/)
  (hasProof := true) (latexEnv := "proposition")]
theorem MINDEC_mu_frontEnd {n p r0 : ℕ} (μ : Mod) (D : SystemData n p r0)
    (hC : D.C.rank = p) (hL0 : D.L0.rank = r0)
    (hCL : (Matrix.fromRows D.C D.L0).rank = p + r0) :
    qMin (frontEnd μ D).2 = MINDEC_mu μ D + delta μ p := by
  -- 01.03.03.5：slot/full 为恒等映射；io 用 stackData、三条秩条件与 FreeMin 的堆叠关系。
  cases μ with
  | slot =>
      have hq : qMin D = MINDEC_mu .slot D := (MINDEC_mu_slot_eq_qMin D).symm
      simpa [frontEnd, delta] using hq
  | full =>
      have hq : qMin D = MINDEC_mu .full D := (MINDEC_mu_full_eq_qMin D hL0).symm
      simpa [frontEnd, delta] using hq
  | io =>
      have hrankStack : (stackData D).L0.rank = r0 + p :=
        stackData_L0_rank_eq D hCL
      have hqStack : qMin (stackData D) = MINDEC_mu .full (stackData D) :=
        (MINDEC_mu_full_eq_qMin (stackData D) hrankStack).symm
      have hminFull := MINDEC_mu_eq_r0_add_FreeMin .full (stackData D)
      have hminIo := MINDEC_mu_eq_r0_add_FreeMin .io D
      have hfree := freeMin_io_eq_full_stack D hC
      have hmain : qMin (stackData D) =
          MINDEC_mu .io D + (p : WithTop ℕ) := by
        calc
          qMin (stackData D) = MINDEC_mu .full (stackData D) := hqStack
          _ = ((r0 + p : ℕ) : WithTop ℕ) + FreeMin .full (stackData D) := by
            simpa using hminFull
          _ = ((r0 + p : ℕ) : WithTop ℕ) + FreeMin .io D := by rw [← hfree]
          _ = ((r0 : WithTop ℕ) + (p : WithTop ℕ)) + FreeMin .io D := by
            rw [Nat.cast_add]
          _ = ((r0 : WithTop ℕ) + FreeMin .io D) + (p : WithTop ℕ) := by
            ac_rfl
          _ = MINDEC_mu .io D + (p : WithTop ℕ) := by
            rw [hminIo]
      simpa [frontEnd, delta] using hmain

-- 01.03.03.5 · 用原定理检查独立陈述的完整类型。
example : MINDEC_mu_frontEnd_statement := @MINDEC_mu_frontEnd

/-- 规定行模型的前端行数公式（无额外模型条件）。 -/
@[blueprint "lift.slot"
  (title := /-- 01.03.03 §3.5 规定行前端 -/)
  (statement := /-- $\mu=\mathrm{slot}$ 时 $q_{\min}(\Phi_\mu)=m_\mu+\delta_\mu$，顶值保持。 -/)
  (proof := /-- 前端为恒等，偏移为零，空解集对应空解集。 -/)
  (hasProof := true) (latexEnv := "proposition")]
theorem MINDEC_mu_frontEnd_slot {n p r0 : ℕ} (D : SystemData n p r0) :
    qMin (frontEnd .slot D).2 = MINDEC_mu .slot D + delta .slot p := by
  -- slot 分支：frontEnd 与 delta 都是恒等/零。
  have hq : qMin D = MINDEC_mu .slot D := (MINDEC_mu_slot_eq_qMin D).symm
  simpa [frontEnd, delta] using hq

-- 01.03.03.5 · 用原定理检查独立陈述的完整类型。
example : MINDEC_mu_frontEnd_slot_statement := @MINDEC_mu_frontEnd_slot

/-- 行满秩模型的前端行数公式。 -/
@[blueprint "lift.full"
  (title := /-- 01.03.03 §3.5 满秩前端 -/)
  (statement := /-- 固定块满行秩时，$\mu=\mathrm{full}$ 时 $q_{\min}(\Phi_\mu)=m_\mu+\delta_\mu$，顶值保持。 -/)
  (proof := /-- 最小行数处普通见证均满行秩，反向忘去约束，空解集对应空解集。 -/)
  (hasProof := true) (latexEnv := "proposition")]
theorem MINDEC_mu_frontEnd_full {n p r0 : ℕ} (D : SystemData n p r0)
    (hL0 : D.L0.rank = r0) :
    qMin (frontEnd .full D).2 = MINDEC_mu .full D + delta .full p := by
  -- full 分支：frontEnd 恒等，用 01.02.02.7 的 full 版。
  have hq : qMin D = MINDEC_mu .full D := (MINDEC_mu_full_eq_qMin D hL0).symm
  simpa [frontEnd, delta] using hq

-- 01.03.03.5 · 用原定理检查独立陈述的完整类型。
example : MINDEC_mu_frontEnd_full_statement := @MINDEC_mu_frontEnd_full

/-- 输出独立模型的前端行数公式。 -/
@[blueprint "lift.io"
  (title := /-- 01.03.03 §3.5 独立前端 -/)
  (statement := /-- 若 $\operatorname{rank}C=p,\ \operatorname{rank}L_0=r_0,\ \operatorname{rank}[C;L_0]=p+r_0$，则$\mu=\mathrm{io}$ 时 $q_{\min}(\Phi_\mu)=m_\mu+\delta_\mu$，顶值保持。 -/)
  (proof := /-- 输出堆叠保持最小自由行数，固定行数增加 $p$，扩充固定块满秩，空解集对应空解集。 -/)
  (hasProof := true) (latexEnv := "proposition")]
theorem MINDEC_mu_frontEnd_io {n p r0 : ℕ} (D : SystemData n p r0)
    (hC : D.C.rank = p) (_hL0 : D.L0.rank = r0)
    (hCL : (Matrix.fromRows D.C D.L0).rank = p + r0) :
    qMin (frontEnd .io D).2 = MINDEC_mu .io D + delta .io p := by
  -- io 分支：frontEnd 为 stackData 且 delta=p；先用 stackData 的秩条件化为 full 问题。
  have hrankStack : (stackData D).L0.rank = r0 + p :=
    stackData_L0_rank_eq D hCL
  have hqStack : qMin (stackData D) = MINDEC_mu .full (stackData D) :=
    (MINDEC_mu_full_eq_qMin (stackData D) hrankStack).symm
  have hminFull := MINDEC_mu_eq_r0_add_FreeMin .full (stackData D)
  have hminIo := MINDEC_mu_eq_r0_add_FreeMin .io D
  have hfree := freeMin_io_eq_full_stack D hC
  have hmain : qMin (stackData D) = MINDEC_mu .io D + (p : WithTop ℕ) := by
    calc
      qMin (stackData D) = MINDEC_mu .full (stackData D) := hqStack
      _ = ((r0 + p : ℕ) : WithTop ℕ) + FreeMin .full (stackData D) := by
        simpa using hminFull
      _ = ((r0 + p : ℕ) : WithTop ℕ) + FreeMin .io D := by rw [← hfree]
      _ = ((r0 : WithTop ℕ) + (p : WithTop ℕ)) + FreeMin .io D := by
        rw [Nat.cast_add]
      _ = ((r0 : WithTop ℕ) + FreeMin .io D) + (p : WithTop ℕ) := by
        ac_rfl
      _ = MINDEC_mu .io D + (p : WithTop ℕ) := by
        rw [hminIo]
  simpa [frontEnd, delta] using hmain

-- 01.03.03.5 · 用原定理检查独立陈述的完整类型。
example : MINDEC_mu_frontEnd_io_statement := @MINDEC_mu_frontEnd_io

/-- Claim 01.03.03.5：模型原生最小阶的前端公式（加法形式）。 -/
@[blueprint "lift.front"
  (title := /-- 01.03.03 §3.5 最优阶前端 -/)
  (statement := /-- 若 $\operatorname{rank}C=p,\ \operatorname{rank}L_0=r_0,\ \operatorname{rank}[C;L_0]=p+r_0$，则对任意模型 $\mu$ 有 $\mathrm{OPT}(\Phi_\mu)=o_\mu+\delta_\mu$。 -/)
  (proof := /-- 按三种模型分类，分别使用恒等、满秩约束消去和输出堆叠。源和目标的固定块均满行秩，将行数等式换为阶等式。 -/)
  (hasProof := true) (latexEnv := "proposition")]
theorem OPT_mu_frontEnd {n p r0 : ℕ} (μ : Mod) (D : SystemData n p r0)
    (hC : D.C.rank = p) (hL0 : D.L0.rank = r0)
    (hCL : (Matrix.fromRows D.C D.L0).rank = p + r0) :
    OPT (frontEnd μ D).2 = OPT_mu μ D + delta μ p := by
  -- 01.03.03.5：先用 OPT=MINDEC（01.02.02.7）化为 qMin，再用 MINDEC 的前端公式。
  classical
  have hOptFront : OPT (frontEnd μ D).2 = qMin (frontEnd μ D).2 := by
    cases μ with
    | slot => simpa [frontEnd, MINDEC] using OPT_eq_MINDEC D hL0
    | full => simpa [frontEnd, MINDEC] using OPT_eq_MINDEC D hL0
    | io =>
        have hrankStack : (stackData D).L0.rank = r0 + p :=
          stackData_L0_rank_eq D hCL
        simpa [frontEnd, MINDEC] using
          OPT_eq_MINDEC (stackData D) hrankStack
  calc
    OPT (frontEnd μ D).2 = qMin (frontEnd μ D).2 := hOptFront
    _ = MINDEC_mu μ D + delta μ p := MINDEC_mu_frontEnd μ D hC hL0 hCL
    _ = OPT_mu μ D + delta μ p := by
      rw [OPT_mu_eq_MINDEC_mu μ D hL0]

-- 01.03.03.5 · 用原定理检查独立陈述的完整类型。
example : OPT_mu_frontEnd_statement := @OPT_mu_frontEnd

/-- 规定行模型的前端阶公式（无额外模型条件）。 -/
@[blueprint "lift.optSlot"
  (title := /-- 01.03.03 §3.5 规定行最优阶 -/)
  (statement := /-- 固定块满行秩时，$\mu=\mathrm{slot}$ 时 $\mathrm{OPT}(\Phi_\mu)=o_\mu+\delta_\mu$。 -/)
  (proof := /-- 前端为恒等，偏移为零。源和目标的固定块均满行秩，将行数等式换为阶等式。 -/)
  (hasProof := true) (latexEnv := "proposition")]
theorem OPT_mu_frontEnd_slot {n p r0 : ℕ} (D : SystemData n p r0)
    (hL0 : D.L0.rank = r0) :
    OPT (frontEnd .slot D).2 = OPT_mu .slot D + delta .slot p := by
  -- slot 分支。
  have hOpt : OPT D = qMin D := by
    simpa [MINDEC] using OPT_eq_MINDEC D hL0
  have hq := MINDEC_mu_frontEnd_slot D
  calc
    OPT D = qMin D := hOpt
    _ = MINDEC_mu .slot D + delta .slot p := hq
    _ = OPT_mu .slot D + delta .slot p := by
      rw [← OPT_mu_eq_MINDEC_mu_slot D hL0]

-- 01.03.03.5 · 用原定理检查独立陈述的完整类型。
example : OPT_mu_frontEnd_slot_statement := @OPT_mu_frontEnd_slot

/-- 行满秩模型的前端阶公式。 -/
@[blueprint "lift.optFull"
  (title := /-- 01.03.03 §3.5 满秩最优阶 -/)
  (statement := /-- 固定块满行秩时，$\mu=\mathrm{full}$ 时 $\mathrm{OPT}(\Phi_\mu)=o_\mu+\delta_\mu$。 -/)
  (proof := /-- 最小行数处普通见证均满行秩，反向忘去约束。源和目标的固定块均满行秩，将行数等式换为阶等式。 -/)
  (hasProof := true) (latexEnv := "proposition")]
theorem OPT_mu_frontEnd_full {n p r0 : ℕ} (D : SystemData n p r0)
    (hL0 : D.L0.rank = r0) :
    OPT (frontEnd .full D).2 = OPT_mu .full D + delta .full p := by
  -- full 分支。
  have hOpt : OPT D = qMin D := by
    simpa [MINDEC] using OPT_eq_MINDEC D hL0
  have hq := MINDEC_mu_frontEnd_full D hL0
  calc
    OPT D = qMin D := hOpt
    _ = MINDEC_mu .full D + delta .full p := hq
    _ = OPT_mu .full D + delta .full p := by
      rw [← OPT_mu_eq_MINDEC_mu_full D]

-- 01.03.03.5 · 用原定理检查独立陈述的完整类型。
example : OPT_mu_frontEnd_full_statement := @OPT_mu_frontEnd_full

/-- 输出独立模型的前端阶公式。 -/
@[blueprint "lift.optIO"
  (title := /-- 01.03.03 §3.5 独立最优阶 -/)
  (statement := /-- 若 $\operatorname{rank}C=p,\ \operatorname{rank}L_0=r_0,\ \operatorname{rank}[C;L_0]=p+r_0$，则$\mu=\mathrm{io}$ 时 $\mathrm{OPT}(\Phi_\mu)=o_\mu+\delta_\mu$。 -/)
  (proof := /-- 输出堆叠保持最小自由行数，固定行数增加 $p$，扩充固定块满秩。源和目标的固定块均满行秩，将行数等式换为阶等式。 -/)
  (hasProof := true) (latexEnv := "proposition")]
theorem OPT_mu_frontEnd_io {n p r0 : ℕ} (D : SystemData n p r0)
    (hC : D.C.rank = p) (hL0 : D.L0.rank = r0)
    (hCL : (Matrix.fromRows D.C D.L0).rank = p + r0) :
    OPT (frontEnd .io D).2 = OPT_mu .io D + delta .io p := by
  -- io 分支。
  have hrankStack : (stackData D).L0.rank = r0 + p :=
    stackData_L0_rank_eq D hCL
  have hOpt : OPT (stackData D) = qMin (stackData D) := by
    simpa [MINDEC] using OPT_eq_MINDEC (stackData D) hrankStack
  have hq := MINDEC_mu_frontEnd_io D hC hL0 hCL
  calc
    OPT (stackData D) = qMin (stackData D) := hOpt
    _ = MINDEC_mu .io D + delta .io p := hq
    _ = OPT_mu .io D + delta .io p := by
      rw [← OPT_mu_eq_MINDEC_mu_io D]

-- 01.03.03.5 · 用原定理检查独立陈述的完整类型。
example : OPT_mu_frontEnd_io_statement := @OPT_mu_frontEnd_io

/-- Claim 01.03.03.6：`OPT+FIND` 框架在模型上标下的提升。 -/
@[blueprint "lift.correct"
  (title := /-- 01.03.03 §3.6 模型构造提升 -/)
  (statement := /-- 固定块满行秩时，对任意模型，若 $o_\mu=q<\infty$ 则 $q$ 行解存在且每个解最优、阶为 $q$。若 $o_\mu=+\infty$ 则处处无解。 -/)
  (proof := /-- 将最优阶换成最小行数。有限时取达到最小值的见证，用阶上下界夹出等号。顶值时任何见证都会给出有限上界。 -/)
  (hasProof := true) (latexEnv := "theorem")]
theorem OPT_FIND_mu_correct {n p r0 : ℕ} (μ : Mod) (D : SystemData n p r0)
    (hL0 : D.L0.rank = r0) :
    (∀ q : ℕ, OPT_mu μ D = (q : WithTop ℕ) →
      (∃ R : Matrix (Fin (q - r0)) (Fin n) ℝ, R ∈ ModelFIND μ D q) ∧
      (∀ R : Matrix (Fin (q - r0)) (Fin n) ℝ, R ∈ ModelFIND μ D q →
        FIND_min_mu μ D q R ∧
          ord (Matrix.fromRows D.L0 R) = q)) ∧
    (OPT_mu μ D = ⊤ →
      ∀ q : ℕ, ¬ ∃ R : Matrix (Fin (q - r0)) (Fin n) ℝ,
        R ∈ ModelFIND μ D q) := by
  -- 01.03.03.6：有限分支由 MINDEC_mu 条件、模型解和 01.02.02.8 得到；
  -- 无解分支由 MINDEC_mu=⊤ 推出。
  classical
  constructor
  · intro q hopt
    have hmindec : MINDEC_mu μ D = (q : WithTop ℕ) := by
      rw [← OPT_mu_eq_MINDEC_mu μ D hL0]
      exact hopt
    have hfeas : ModelFeasible μ D q :=
      modelFeasible_of_MINDEC_mu_eq μ D hmindec
    have hnonempty : ∃ R : Matrix (Fin (q - r0)) (Fin n) ℝ,
        R ∈ ModelFIND μ D q := by
      rcases hfeas with ⟨hq, R, hR⟩
      exact ⟨R, hq, hR⟩
    refine ⟨hnonempty, ?_⟩
    intro R hR
    cases μ with
    | slot =>
        have hOPTslot : OPT_mu .slot D = OPT D := OPT_mu_slot_eq_OPT D hL0
        have hOPT : OPT D = (q : WithTop ℕ) := by
          rw [← hOPTslot]
          exact hopt
        have hAll := (OPT_FIND_correct D hL0 q hOPT).1 R hR
        have hfind : FIND_min_mu .slot D q R := by
          refine ⟨hAll.1.1, hAll.1.2, ?_⟩
          have hordEq := hAll.2
          rw [hOPT] at hordEq
          rw [hopt]
          exact_mod_cast hordEq
        have hord : ord (Matrix.fromRows D.L0 R) = q := by
          have := hAll.2
          rw [hOPT] at this
          exact_mod_cast this
        exact ⟨hfind, hord⟩
    | full =>
        have hord : ord (Matrix.fromRows D.L0 R) = q := by
          have hval : ModelValid .full D (q - r0) R := hR.2
          have := full_valid_order D hval
          rw [this, Nat.add_sub_of_le hR.1]
        have hfind : FIND_min_mu .full D q R := by
          refine ⟨hR.1, hR.2, ?_⟩
          rw [hopt]
          exact_mod_cast hord
        exact ⟨hfind, hord⟩
    | io =>
        have hord : ord (Matrix.fromRows D.L0 R) = q := by
          have hval : ModelValid .io D (q - r0) R := hR.2
          have := io_valid_order D hval
          rw [this, Nat.add_sub_of_le hR.1]
        have hfind : FIND_min_mu .io D q R := by
          refine ⟨hR.1, hR.2, ?_⟩
          rw [hopt]
          exact_mod_cast hord
        exact ⟨hfind, hord⟩
  · intro htop q hR
    have hmindec : MINDEC_mu μ D = ⊤ := by
      rw [← OPT_mu_eq_MINDEC_mu μ D hL0]
      exact htop
    have hno := not_modelFeasible_of_MINDEC_mu_eq_top μ D hmindec
    rcases hR with ⟨R, hR⟩
    exact hno ⟨q, hR.1, R, hR.2⟩

-- 01.03.03.6 · 用原定理检查独立陈述的完整类型。
example : OPT_FIND_mu_correct_statement := @OPT_FIND_mu_correct

end Q1.Observer.Lifting
