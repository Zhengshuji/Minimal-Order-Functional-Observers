import Architect
import Q1.Observer.Model.Main
import Q1.Observer.RowSlots.Main
import Q1.Observer.Optimization.Internal.Equivalence

namespace Q1.Observer.Optimization

open Matrix
open Q1.Observer.Model
open Q1.LinearAlgebra.RowCore

/-- Claim 01.02.02.7：`rank L₀ = r₀` 时，最小可行行数等于最小可行观测器阶。 -/
@[blueprint "slot.optimum"
  (title := /-- 01.02.02 §3.7 最小阶与最小行数 -/)
  (statement := /-- 若 $L_0$ 满行秩，则 $\mathrm{OPT}=\mathrm{MINDEC}$，包括无解情形。 -/)
  (proof := /-- 任意可行设计可保留固定块并压至其阶，反向用阶不超过行数。两个集合同时为空。 -/)
  (hasProof := true) (latexEnv := "theorem")]
theorem OPT_eq_MINDEC {n p r0 : ℕ} (D : SystemData n p r0)
    (hrank0 : D.L0.rank = r0) :
    OPT D = MINDEC D := by
  classical
  apply le_antisymm
  · by_cases hT : ∃ q, Feasible D q
    · let q0 := firstFeasible D hT
      have hFEAS : Feasible D q0 := feasible_firstFeasible D hT
      have hQM : MINDEC D = (q0 : WithTop ℕ) := by
        simpa [MINDEC] using qMin_eq_find D hT
      obtain ⟨hq0, hfree⟩ := hFEAS
      obtain ⟨R, hR⟩ := hfree
      have hmem : ord (Matrix.fromRows D.L0 R) ∈ orderSpectrum D :=
        ⟨q0 - r0, R, hR, rfl⟩
      have hOPTle : OPT D ≤ (ord (Matrix.fromRows D.L0 R) : WithTop ℕ) := by
        unfold OPT
        exact minOfNatSet_le ⟨_, hmem⟩ hmem
      have hordle : ord (Matrix.fromRows D.L0 R) ≤ q0 := by
        rw [ord]
        have hcard : Fintype.card (Fin r0 ⊕ Fin (q0 - r0)) = q0 := by
          simp
          omega
        have hle := Matrix.rank_le_card_height (Matrix.fromRows D.L0 R)
        simpa [hcard] using hle
      calc
        OPT D ≤ (ord (Matrix.fromRows D.L0 R) : WithTop ℕ) := hOPTle
        _ ≤ (q0 : WithTop ℕ) := by exact_mod_cast hordle
        _ = MINDEC D := hQM.symm
    · have hQM : MINDEC D = ⊤ := by
        rw [MINDEC, qMin_eq_top_iff]
        exact hT
      rw [hQM]
      exact le_top
  · by_cases hS : ∃ o, o ∈ orderSpectrum D
    · obtain ⟨o, ho, hOPT⟩ := minOfNatSet_exists_mem (orderSpectrum D) hS
      obtain ⟨r, R, hR, hord⟩ := ho
      obtain ⟨R', hR', hrank'⟩ := exists_validRows_of_rank D hrank0 hR
      have hrank_ge := rank_ge_of_validRows D hrank0 hR
      have hord' : (Matrix.fromRows D.L0 R).rank = o := by
        simpa [ord] using hord
      have hFeas : Feasible D o := by
        refine ⟨by omega, ?_⟩
        rw [show o - r0 = (Matrix.fromRows D.L0 R).rank - r0 by omega]
        exact ⟨R', hR'⟩
      have hqmin : MINDEC D ≤ (o : WithTop ℕ) := by
        simpa [MINDEC] using qMin_le_of_feasible D hFeas
      change MINDEC D ≤ minOfNatSet (orderSpectrum D)
      rw [hOPT]
      exact hqmin
    · have hOPT : OPT D = ⊤ := by
        unfold OPT
        rw [minOfNatSet_eq_top_iff]
        exact hS
      rw [hOPT]
      exact le_top

-- 01.02.02.7 · 用原定理检查独立陈述的完整类型。
example : OPT_eq_MINDEC_statement := @OPT_eq_MINDEC

/-- Claim 01.02.02.8（有限情形）：最小可行阶处任意可行自由行块都达到该阶并给出 `MINFIND` 解。 -/
@[blueprint "slot.finite"
  (title := /-- 01.02.02 §3.8 有限最优值 -/)
  (statement := /-- 若固定块满行秩且 $\mathrm{OPT}=q<\infty$，则每个 $q$ 行可行设计均最优，并且存在最优设计。 -/)
  (proof := /-- 最小可行行数为 $q$ 且可达。任意见证的阶介于最优值与行数之间。 -/)
  (hasProof := true) (latexEnv := "proposition")]
theorem OPT_FIND_correct {n p r0 : ℕ} (D : SystemData n p r0)
    (hrank0 : D.L0.rank = r0) (q : ℕ) (hopt : OPT D = (q : WithTop ℕ)) :
    (∀ R : Matrix (Fin (q - r0)) (Fin n) ℝ,
      ValidRowBlock D q R → FIND_min D q R) ∧ MINFIND D := by
  classical
  have hMINDEC : MINDEC D = (q : WithTop ℕ) := by
    rw [← OPT_eq_MINDEC D hrank0, hopt]
  have hFeas : Feasible D q := by
    have hqFinite : MINDEC D ≠ ⊤ := by rw [hMINDEC]; simp
    have hExist : ∃ q', Feasible D q' := by
      by_contra hno
      apply hqFinite
      exact (qMin_eq_top_iff D).mpr hno
    have hq : q = firstFeasible D hExist := by
      have h := qMin_eq_find D hExist
      have hqMin : qMin D = (q : WithTop ℕ) := by
        simpa [MINDEC] using hMINDEC
      have h' : (q : WithTop ℕ) = (firstFeasible D hExist : WithTop ℕ) := by
        rw [← hqMin, h]
      exact_mod_cast h'
    rw [hq]
    exact feasible_firstFeasible D hExist
  have hAll : ∀ R : Matrix (Fin (q - r0)) (Fin n) ℝ,
      ValidRowBlock D q R → FIND_min D q R := by
    intro R hR
    have hordle : ord (Matrix.fromRows D.L0 R) ≤ q := by
      rw [ord]
      have hcard : Fintype.card (Fin r0 ⊕ Fin (q - r0)) = q := by
        simp
        exact Nat.add_sub_of_le hFeas.1
      have hle := Matrix.rank_le_card_height (Matrix.fromRows D.L0 R)
      simpa [hcard] using hle
    have hordge : (q : WithTop ℕ) ≤ (ord (Matrix.fromRows D.L0 R) : WithTop ℕ) := by
      have hmem : ord (Matrix.fromRows D.L0 R) ∈ orderSpectrum D :=
        ⟨q - r0, R, hR.2, rfl⟩
      have hmin : OPT D ≤ (ord (Matrix.fromRows D.L0 R) : WithTop ℕ) := by
        unfold OPT
        exact minOfNatSet_le ⟨_, hmem⟩ hmem
      rw [hopt] at hmin
      exact hmin
    have hordeq : ord (Matrix.fromRows D.L0 R) = q := by
      have hge' : q ≤ ord (Matrix.fromRows D.L0 R) := by
        exact_mod_cast hordge
      exact le_antisymm hordle hge'
    have hordOPT : ord (Matrix.fromRows D.L0 R) = OPT D := by
      rw [hopt]
      exact_mod_cast hordeq
    exact ⟨hR, hordOPT⟩
  constructor
  · exact hAll
  · obtain ⟨R, hRfree⟩ := hFeas.2
    have hRblock : ValidRowBlock D q R := ⟨hFeas.1, hRfree⟩
    exact ⟨q, R, hAll R hRblock⟩

-- 01.02.02.8 · 用原定理检查独立陈述的完整类型。
example : OPT_FIND_correct_statement := @OPT_FIND_correct

/-- Claim 01.02.02.8（无可行情形）。 -/
@[blueprint "slot.infinite"
  (title := /-- 01.02.02 §3.8 无穷最优值 -/)
  (statement := /-- 若固定块满行秩且 $\mathrm{OPT}=+\infty$，则不存在任何有效的 $(q,R)$。 -/)
  (proof := /-- 若有见证，其有限阶给出最优值的有限上界，矛盾。 -/)
  (hasProof := true) (latexEnv := "proposition")]
theorem OPT_FIND_correct_top {n p r0 : ℕ} (D : SystemData n p r0)
    (_hrank0 : D.L0.rank = r0) (hopt : OPT D = ⊤) :
    ¬ ∃ q R, ValidRowBlock D q R := by
  classical
  rintro ⟨q, R, hR⟩
  have hRfeas : Feasible D q := by
    refine ⟨?_, ?_⟩
    · exact hR.1
    · exact ⟨R, hR.2⟩
  have hMem : ord (Matrix.fromRows D.L0 R) ∈ orderSpectrum D :=
    ⟨q - r0, R, hR.2, rfl⟩
  have hOPTle : OPT D ≤ (ord (Matrix.fromRows D.L0 R) : WithTop ℕ) := by
    unfold OPT
    exact minOfNatSet_le ⟨_, hMem⟩ hMem
  rw [hopt] at hOPTle
  exact WithTop.not_top_le_coe _ hOPTle

-- 01.02.02.8 · 用原定理检查独立陈述的完整类型。
example : OPT_FIND_correct_top_statement := @OPT_FIND_correct_top

end Q1.Observer.Optimization
