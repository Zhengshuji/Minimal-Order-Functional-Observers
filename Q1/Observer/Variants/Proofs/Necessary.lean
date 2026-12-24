import Architect
import Q1.Observer.Model.Main
import Q1.Observer.RowSlots.Main
import Q1.Observer.Variants.Internal.Necessary

namespace Q1.Observer.Variants

open Matrix
open Q1.LinearAlgebra.RowCore
open Q1.Observer.Model

/-- Claim 01.03.01.5：行满秩模型的必要条件。 -/
@[blueprint "variants.full"
  (title := /-- 01.03.01 §3.5 满行秩必要条件 -/)
  (statement := /-- 满秩模型可行蕴含 $\operatorname{rank}L_0=r_0$ 且 $q\le n$。 -/)
  (proof := /-- 自由块至多贡献 $q-r_0$ 维，整体秩又不超过列数。 -/)
  (hasProof := true) (latexEnv := "proposition")]
theorem rowFullRank_necessary {n p r0 : ℕ} (D : SystemData n p r0) {r : ℕ}
    {R : Matrix (Fin r) (Fin n) ℝ} (h : ModelValid .full D r R) :
    D.L0.rank = r0 ∧ r0 + r ≤ n := by
  rcases h with ⟨_, hLrank⟩
  have hL0le : D.L0.rank ≤ r0 := by
    simpa using Matrix.rank_le_card_height D.L0
  have hRle : R.rank ≤ r := by
    simpa using Matrix.rank_le_card_height R
  have hle : (Matrix.fromRows D.L0 R).rank ≤ D.L0.rank + R.rank :=
    rank_fromRows_le D.L0 R
  have hrank0 : D.L0.rank = r0 := by omega
  have hq : r0 + r ≤ n := by
    have hwidth : (Matrix.fromRows D.L0 R).rank ≤ n := by
      simpa using Matrix.rank_le_card_width (Matrix.fromRows D.L0 R)
    omega
  exact ⟨hrank0, hq⟩

-- 01.03.01.5 · 用原定理检查独立陈述的完整类型。
example : rowFullRank_necessary_statement := @rowFullRank_necessary

/-- Claim 01.03.01.7：输出独立模型的必要条件。 -/
@[blueprint "variants.io"
  (title := /-- 01.03.01 §3.7 输出独立必要条件 -/)
  (statement := /-- 输出独立可行蕴含 $\operatorname{rank}L_0=r_0$、$\operatorname{rank}[C;L_0]=\operatorname{rank}C+r_0$、$q\le n-\operatorname{rank}C$ 且 $\operatorname{rank}L=q$。 -/)
  (proof := /-- 比较堆叠秩与分块秩之和，再用自由块的行数和环境维数作上界。 -/)
  (hasProof := true) (latexEnv := "proposition")]
theorem outputIndependent_necessary {n p r0 : ℕ} (D : SystemData n p r0) {r : ℕ}
    {R : Matrix (Fin r) (Fin n) ℝ} (h : ModelValid .io D r R) :
    D.L0.rank = r0 ∧
      (Matrix.fromRows D.C D.L0).rank = D.C.rank + r0 ∧
      r0 + r ≤ n - D.C.rank ∧
      (Matrix.fromRows D.L0 R).rank = r0 + r := by
  rcases h with ⟨hvalid, hio⟩
  let L := Matrix.fromRows D.L0 R
  have hio' : (Matrix.fromRows D.C L).rank = D.C.rank + (r0 + r) := by
    simpa [L] using hio
  have hLle : L.rank ≤ r0 + r := by
    simpa [L] using Matrix.rank_le_card_height L
  have hCLle : (Matrix.fromRows D.C L).rank ≤ D.C.rank + L.rank :=
    rank_fromRows_le D.C L
  have hLrank : L.rank = r0 + r := by omega
  have hL0le : D.L0.rank ≤ r0 := by
    simpa using Matrix.rank_le_card_height D.L0
  have hRle : R.rank ≤ r := by
    simpa using Matrix.rank_le_card_height R
  have hle : L.rank ≤ D.L0.rank + R.rank := by
    simpa [L] using rank_fromRows_le D.L0 R
  have hrank0 : D.L0.rank = r0 := by omega
  have h1 : (Matrix.fromRows D.C D.L0).rank ≤ D.C.rank + r0 := by
    have hle' : (Matrix.fromRows D.C D.L0).rank ≤ D.C.rank + D.L0.rank :=
      rank_fromRows_le D.C D.L0
    omega
  have h2 : D.C.rank + r0 ≤ (Matrix.fromRows D.C D.L0).rank := by
    have hthree : (Matrix.fromRows D.C (Matrix.fromRows D.L0 R)).rank ≤
        (Matrix.fromRows D.C D.L0).rank + R.rank :=
      rank_fromRows_three_le D.C D.L0 R
    omega
  have hc : (Matrix.fromRows D.C D.L0).rank = D.C.rank + r0 := by omega
  have hq : r0 + r ≤ n - D.C.rank := by
    have hwidth : (Matrix.fromRows D.C L).rank ≤ n := by
      simpa using Matrix.rank_le_card_width (Matrix.fromRows D.C L)
    omega
  exact ⟨hrank0, hc, hq, hLrank⟩

-- 01.03.01.7 · 用原定理检查独立陈述的完整类型。
example : outputIndependent_necessary_statement := @outputIndependent_necessary

/-- Claim 01.03.01.8：`C` 行满秩时输出独立模型的加强必要条件。 -/
@[blueprint "variants.independent"
  (title := /-- 01.03.01 §3.8 输出满秩时的加强条件 -/)
  (statement := /-- 若 $C$ 满行秩且输出独立设计可行，则 $L_0,L$ 均满行秩，$\operatorname{rank}[C;L_0]=p+r_0$，$q\le n-p$，且固定行与输出行空间交为零。 -/)
  (proof := /-- 代入输出秩，按子空间和与交的维数公式得交空间维数为零。 -/)
  (hasProof := true) (latexEnv := "proposition")]
theorem outputIndependent_necessary_of_rankC {n p r0 : ℕ} (D : SystemData n p r0) {r : ℕ}
    {R : Matrix (Fin r) (Fin n) ℝ} (hC : D.C.rank = p)
    (h : ModelValid .io D r R) :
    (Matrix.fromRows D.C D.L0).rank = p + r0 ∧
      r0 + r ≤ n - p ∧
      (Matrix.fromRows D.L0 R).rank = r0 + r ∧
      rowSpace D.L0 ⊓ rowSpace D.C = ⊥ ∧
      D.L0.rank = r0 := by
  have h7 := outputIndependent_necessary D h
  refine ⟨?_, ?_, h7.2.2.2, ?_, h7.1⟩
  · simpa [hC] using h7.2.1
  · simpa [hC] using h7.2.2.1
  · have hsup : (Matrix.fromRows D.C D.L0).rank =
        Module.finrank ℝ ↥(rowSpace D.C ⊔ rowSpace D.L0) := by
      rw [rank_eq_finrank_rowSpace, rowSpace_fromRows]
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq (rowSpace D.C) (rowSpace D.L0)
    have hCdim : Module.finrank ℝ ↥(rowSpace D.C) = p := by
      rw [← rank_eq_finrank_rowSpace, hC]
    have hL0dim : Module.finrank ℝ ↥(rowSpace D.L0) = r0 := by
      rw [← rank_eq_finrank_rowSpace, h7.1]
    have hEq : Module.finrank ℝ ↥(rowSpace D.C) +
        Module.finrank ℝ ↥(rowSpace D.L0) =
        Module.finrank ℝ ↥(rowSpace D.C ⊔ rowSpace D.L0) +
        Module.finrank ℝ ↥(rowSpace D.C ⊓ rowSpace D.L0) := hdim.symm
    have hsupdim : Module.finrank ℝ ↥(rowSpace D.C ⊔ rowSpace D.L0) = p + r0 := by
      rw [← hsup, h7.2.1, hC]
    have hzero : Module.finrank ℝ ↥(rowSpace D.C ⊓ rowSpace D.L0) = 0 := by
      rw [hCdim, hL0dim, hsupdim] at hEq
      omega
    have hzero' : Module.finrank ℝ ↥(rowSpace D.L0 ⊓ rowSpace D.C) = 0 := by
      simpa [inf_comm] using hzero
    exact Submodule.finrank_eq_zero.mp hzero'

-- 01.03.01.8 · 用原定理检查独立陈述的完整类型。
example : outputIndependent_necessary_of_rankC_statement := @outputIndependent_necessary_of_rankC

end Q1.Observer.Variants
