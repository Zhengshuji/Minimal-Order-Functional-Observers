import Architect
import Q1.Foundations.Interfaces
import Q1.Observer.Lifting.Main
import Q1.Algorithm.BinarySearch.Main

namespace Q1.Foundations
open Q1.Observer.Model Q1.Observer.Variants Q1.Observer.Optimization
open Q1.Observer.Lifting Q1.Algorithm.BinarySearch

@[blueprint "search.integer"
  (title := /-- 01.02.03 §3.5 整数窗口与调用界 -/)
  (statement := /-- 对整数 $r_0\le a$、任意整数 $b$ 和正确判定器，返回窗内最小可行自然数，空解集恰返回空，调用至多 $1+\operatorname{clog}_2(\max(b-a+1,0))$ 次，约定零的上取整对数为零。 -/)
  (proof := /-- 先排除倒置窗口，其余情形两个端点非负，转换为自然数保持次序和区间长度。 -/)
  (hasProof := true) (latexEnv := "theorem")]
theorem integerSearch_correct : integerSearch_correct_statement := by
  intro n p r0 D accept a b ha hdec
  dsimp only
  unfold integerSearch
  split
  · refine ⟨iff_of_true rfl ?_, ?_, Nat.zero_le _⟩
    · rintro ⟨q, h₁, h₂, _⟩
      omega
    · intro m hm
      cases hm
  · have h := binarySearchMINDEC_spec D accept (lo := a.toNat) (hi := b.toNat)
      (by omega) hdec
    have hlen : (b - a + 1).toNat = b.toNat - a.toNat + 1 := by omega
    have left (q : ℕ) : a ≤ (q : ℤ) ↔ a.toNat ≤ q := by omega
    have right (q : ℕ) : (q : ℤ) ≤ b ↔ q ≤ b.toNat := by omega
    simpa only [left, right, hlen] using h

private theorem minZero {s : Set ℕ} (hz : 0 ∈ s) : minOfNatSet s = 0 := by
  classical
  have h : ∃ n, n ∈ s := ⟨0, hz⟩
  unfold minOfNatSet
  rw [dif_pos h, Nat.eq_zero_of_le_zero (Nat.find_min' h hz)]
  rfl

@[blueprint "variants.zero"
  (title := /-- 01.03.01 §3.3 全自由最小值 -/)
  (statement := /-- 无固定行时普通模型和满秩模型的最小行数都为零。 -/)
  (proof := /-- 零行见证在两种模型中均可行，零是自然数下界。 -/)
  (hasProof := true) (latexEnv := "theorem")]
theorem freeMinimum : freeMinimum_statement := by
  intro n p A C
  obtain ⟨R, hR⟩ := fullFree_rankZero A C
  exact ⟨minZero (s := feasibleRowCounts (fullFreeData A C)) ⟨le_rfl, R, hR.1⟩,
    minZero (s := {q | ModelFeasible .full (fullFreeData A C) q}) ⟨le_rfl, R, hR⟩⟩

@[blueprint "observer.full"
  (title := /-- 01.01.01 §3.7 满行秩特例 -/)
  (statement := /-- 若 $n\ge1$、功能可观测且固定块满行秩，则 $n_0$ 行可行。 -/)
  (proof := /-- 代入 $\operatorname{rank}L_0=r_0$ 并化简总行数。 -/)
  (hasProof := true) (latexEnv := "theorem")]
theorem fullRankExtension : fullRankExtension_statement :=
  @Q1.Observer.Existence.feasible_of_full_row_rank

@[blueprint "slot.answer"
  (title := /-- 01.02.02 §3.8 规定行输出规格 -/)
  (statement := /-- 固定块满行秩时存在符合输出关系的结果，成功返回的自由块满足最优设计规格。 -/)
  (proof := /-- 按最优值是否为顶分支。无解取失败，有限时在最小行数处取见证。 -/)
  (hasProof := true) (latexEnv := "theorem")]
theorem slotAnswer : slotAnswer_statement := by
  intro n p r0 D hr
  cases h : OPT D with
  | top =>
    exact ⟨none, ⟨rfl, fun q R hv => OPT_FIND_correct_top D hr h ⟨q, R, hv⟩⟩, by simp⟩
  | coe q =>
    have hmin : qMin D = (q : WithTop ℕ) := (OPT_eq_MINDEC D hr).symm.trans h
    have hex : ∃ x, Feasible D x := by
      by_contra hno
      have ht := (qMin_eq_top_iff D).mpr hno
      rw [hmin] at ht
      simp at ht
    have hq : q = firstFeasible D hex := by
      have e : (q : WithTop ℕ) = (firstFeasible D hex : WithTop ℕ) :=
        hmin.symm.trans (qMin_eq_find D hex)
      exact_mod_cast e
    have hf : Feasible D q := by rw [hq]; exact feasible_firstFeasible D hex
    obtain ⟨hle, R, hv⟩ := hf
    refine ⟨some ⟨q, R⟩, ⟨rfl, hle, hv⟩, ?_⟩
    intro k S e
    cases e
    exact (OPT_FIND_correct D hr q h).1 R ⟨hle, hv⟩

@[blueprint "lift.answer"
  (title := /-- 01.03.03 §3.6 模型输出规格 -/)
  (statement := /-- 若固定块满行秩，则每种模型都有符合输出关系的结果，成功时返回该模型的最优设计。 -/)
  (proof := /-- 按最优值分类，有限时取最小行数处的解，顶值时用处处无解的结论。 -/)
  (hasProof := true) (latexEnv := "theorem")]
theorem modelAnswer : modelAnswer_statement := by
  intro n p r0 μ D hr
  obtain ⟨yes, no⟩ := OPT_FIND_mu_correct μ D hr
  cases h : OPT_mu μ D with
  | top => exact ⟨none, ⟨rfl, fun q R hv => no h q ⟨R, hv⟩⟩, by simp⟩
  | coe q =>
    obtain ⟨⟨R, hv⟩, hall⟩ := yes q h
    refine ⟨some ⟨q, R⟩, ⟨rfl, hv⟩, ?_⟩
    intro k S e
    cases e
    exact (hall R hv).1

end Q1.Foundations
