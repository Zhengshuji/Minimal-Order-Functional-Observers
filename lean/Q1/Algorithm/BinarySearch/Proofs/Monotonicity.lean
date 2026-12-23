import Architect
import Q1.Observer.Optimization.Main
import Q1.Algorithm.BinarySearch.Internal.Monotonicity

namespace Q1.Algorithm.BinarySearch

open Matrix
open Q1.LinearAlgebra.RowCore
open Q1.Observer.Model
open Q1.Observer.Optimization

/-- Claim 01.02.03.1：零自由行判据。 -/
@[blueprint "search.zero"
  (title := /-- 01.02.03 §3.1 无自由行 -/)
  (statement := /-- $\mathrm{DEC}(r_0)$ 当且仅当固定块本身同时满足两条秩条件。 -/)
  (proof := /-- 空自由块不改变行空间，反向直接附加空块。 -/)
  (hasProof := true) (latexEnv := "theorem")]
theorem DEC_zeroFree {n p r0 : ℕ} (D : SystemData n p r0) :
    DEC D r0 ↔
      (rankConditionA D.C D.A D.L0 ∧ rankConditionB D.C D.A D.L0) := by
  -- 4.1：r=0 时自由行块只有空矩阵；可行性等价于 L0 的两条秩条件。
  classical
  have h0 : (0 : Matrix (Fin 0) (Fin n) ℝ) = 0 := rfl
  constructor
  · intro h
    have hfree : FeasibleFree D 0 := by
      simpa using h.2
    obtain ⟨R, hR⟩ := hfree
    have hR0 : R = 0 := Subsingleton.elim _ _
    subst R
    have hrow : rowSpace D.L0 = rowSpace (Matrix.fromRows D.L0 (0 : Matrix (Fin 0) (Fin n) ℝ)) := by
      rw [rowSpace_fromRows]
      simp [rowSpace_zero]
    have hcond : rankConditionA D.C D.A (Matrix.fromRows D.L0 (0 : Matrix (Fin 0) (Fin n) ℝ)) ∧
        rankConditionB D.C D.A (Matrix.fromRows D.L0 (0 : Matrix (Fin 0) (Fin n) ℝ)) := by
      simpa [ValidRows] using hR
    exact (rankConditions_congr_of_rowSpace_eq D.C D.A hrow).mpr hcond
  · intro hcond
    have hrow : rowSpace D.L0 = rowSpace (Matrix.fromRows D.L0 (0 : Matrix (Fin 0) (Fin n) ℝ)) := by
      rw [rowSpace_fromRows]
      simp [rowSpace_zero]
    have hcond' : rankConditionA D.C D.A (Matrix.fromRows D.L0 (0 : Matrix (Fin 0) (Fin n) ℝ)) ∧
        rankConditionB D.C D.A (Matrix.fromRows D.L0 (0 : Matrix (Fin 0) (Fin n) ℝ)) :=
      (rankConditions_congr_of_rowSpace_eq D.C D.A hrow).mp hcond
    have hfree : FeasibleFree D 0 :=
      ⟨0, by simpa [ValidRows] using hcond'⟩
    exact ⟨le_rfl, by simpa using hfree⟩

-- 01.02.03.1 · 用原定理检查独立陈述的完整类型。
example : DEC_zeroFree_statement := @DEC_zeroFree

/-- Claim 01.02.03.2：行数单调性。 -/
@[blueprint "search.successor"
  (title := /-- 01.02.03 §3.2 增加一行 -/)
  (statement := /-- 若 $q\ge r_0$ 且 $\mathrm{DEC}(q)$，则 $\mathrm{DEC}(q+1)$。 -/)
  (proof := /-- 在原自由块末尾补一行零，保持行空间。 -/)
  (hasProof := true) (latexEnv := "theorem")]
theorem DEC_succ {n p r0 : ℕ} (D : SystemData n p r0) {q : ℕ}
    (hq : r0 ≤ q) (h : DEC D q) : DEC D (q + 1) := by
  -- 4.2：第一步补零行在 Internal/Monotonicity 的 feasibleFree_succ；这里完成第二步单调性。
  rcases h with ⟨_, hfree⟩
  have hfree1 : FeasibleFree D ((q + 1) - r0) := by
    rw [show (q + 1) - r0 = (q - r0) + 1 by omega]
    exact feasibleFree_succ D (by simpa [Feasible] using hfree)
  exact ⟨by omega, hfree1⟩

-- 01.02.03.2 · 用原定理检查独立陈述的完整类型。
example : DEC_succ_statement := @DEC_succ

/-- Claim 01.02.03.3：行数饱和性。 -/
@[blueprint "search.saturation"
  (title := /-- 01.02.03 §3.3 饱和性 -/)
  (statement := /-- 若 $q_0\ge r_0$ 可行，则每个 $q\ge q_0$ 可行。 -/)
  (proof := /-- 对行数差归纳，逐步补零行。 -/)
  (hasProof := true) (latexEnv := "theorem")]
theorem DEC_saturation {n p r0 : ℕ} (D : SystemData n p r0) {q0 q : ℕ}
    (hq0 : r0 ≤ q0) (h0 : DEC D q0) (hle : q0 ≤ q) : DEC D q := by
  -- 4.3：对 q - q0 归纳使用 DEC_succ。
  induction q, hle using Nat.le_induction with
  | base => exact h0
  | succ k hk ih => exact DEC_succ D (by omega) ih

-- 01.02.03.3 · 用原定理检查独立陈述的完整类型。
example : DEC_saturation_statement := @DEC_saturation

/-- 可行行数集合是首个可行行数的上射线。 -/
@[blueprint "search.ray"
  (title := /-- 01.02.03 §3.4 上射线 -/)
  (statement := /-- 若存在可行行数，则可行集恰为从第一个可行自然数起的上射线。 -/)
  (proof := /-- 由自然数良序取最小见证，向上封闭给出反向包含。 -/)
  (hasProof := true) (latexEnv := "theorem")]
theorem slot_feasibleSet_eq_upperRay {n p r0 : ℕ} (D : SystemData n p r0)
    (h : ∃ q, Feasible D q) :
    feasibleRowCounts D = Set.Ici (firstFeasible D h) := by
  -- 4.4：非空可行行数集合是首个可行行数的上射线。
  classical
  ext q
  constructor
  · intro hq
    have hle : firstFeasible D h ≤ q := by
      simpa [firstFeasible] using Nat.find_min' h hq
    exact hle
  · intro hq
    have hfirst : Feasible D (firstFeasible D h) := feasible_firstFeasible D h
    have hcond := DEC_saturation D hfirst.1 hfirst hq
    exact hcond

-- 01.02.03.4 · 用原定理检查独立陈述的完整类型。
example : slot_feasibleSet_eq_upperRay_statement := @slot_feasibleSet_eq_upperRay

/-- Claim 01.02.03.4：可行行数集合的非空上射线与空集分支。 -/
@[blueprint "search.minimum"
  (title := /-- 01.02.03 §3.4 上射线起点 -/)
  (statement := /-- 若可行集非空，则 $q_{\min}$ 是首个可行自然数在带顶自然数中的像，可行集是从该数开始的上射线。 -/)
  (proof := /-- 展开带顶最小值的非空分支，并代入上射线表示。 -/)
  (hasProof := true) (latexEnv := "theorem")]
theorem slot_feasibleSet_eq_upperRay_qMin {n p r0 : ℕ} (D : SystemData n p r0)
    (h : ∃ q, Feasible D q) :
    qMin D = (firstFeasible D h : WithTop ℕ) ∧
      feasibleRowCounts D = Set.Ici (firstFeasible D h) := by
  -- 4.4：把 q_min 标识为 firstFeasible，再用上一条上射线结论。
  exact ⟨qMin_eq_find D h, slot_feasibleSet_eq_upperRay D h⟩

-- 01.02.03.4 · 用原定理检查独立陈述的完整类型。
example : slot_feasibleSet_eq_upperRay_qMin_statement := @slot_feasibleSet_eq_upperRay_qMin

end Q1.Algorithm.BinarySearch
