import Architect
import Q1.Observer.Model.Proofs.ComplexRank

namespace Q1.Observer.Model

open Matrix
open Q1.LinearAlgebra.RowCore
variable {K : Type*} [Field K]

/-- 复化与行堆叠相容。 -/
theorem complexify_fromRows {m m' : Type*} {n : ℕ} [Fintype m] [Fintype m']
    (M : Matrix m (Fin n) ℝ) (N : Matrix m' (Fin n) ℝ) :
    complexify (Matrix.fromRows M N) =
      Matrix.fromRows (complexify M) (complexify N) := by
  ext i j
  cases i <;> rfl

/-- 复化矩阵的行与逐项复化行一致。 -/
theorem complexify_apply {m : Type*} {n : ℕ} (M : Matrix m (Fin n) ℝ) (i : m) :
    complexify M i = complexifyVec (M i) := by
  ext j
  rfl

/-- 复化与 `vecMul` 相容。 -/
theorem complexify_vecMul {m : Type*} [Fintype m] {n : ℕ} (u : m → ℝ)
    (M : Matrix m (Fin n) ℝ) :
    complexifyVec (Matrix.vecMul u M)
      = Matrix.vecMul (fun i => (u i : ℂ)) (complexify M) := by
  funext j
  simp [complexifyVec, complexify, Matrix.vecMul_apply_eq_sum, Matrix.map_apply,
    Finset.sum_apply, map_sum, mul_comm]

/-- 复化与可观测块矩阵相容。 -/
theorem complexify_observabilityRows {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    complexify (observabilityRows A C) =
      observabilityRows (complexify A) (complexify C) := by
  funext k j
  have hpow : ∀ t : ℕ,
      complexify (C * A ^ t) = complexify C * (complexify A) ^ t := by
    intro t
    induction t with
    | zero => simp [complexify]
    | succ t ih =>
        rw [pow_succ, ← Matrix.mul_assoc, complexify_mul, ih, pow_succ, Matrix.mul_assoc]
  have h := congrFun (congrFun (hpow (k.1 : ℕ)) k.2) j
  simpa [observabilityRows, complexify] using h

/-- 实矩阵复化不改变行空间：两矩阵实行空间相等，则复化后的复行空间相等。 -/
theorem rowSpace_complexify_eq_of_rowSpace_eq {m m' : Type*} [Fintype m] [Fintype m'] {n : ℕ}
    {M : Matrix m (Fin n) ℝ} {N : Matrix m' (Fin n) ℝ} (h : rowSpace M = rowSpace N) :
    rowSpace (complexify M) = rowSpace (complexify N) := by
  classical
  apply le_antisymm
  · rw [rowSpace, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change complexify M i ∈ rowSpace (complexify N)
    have hi : M i ∈ rowSpace N := by
      rw [← h]
      exact Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨u, hu⟩ := (mem_rowSpace_iff_exists_vecMul N (M i)).mp hi
    have hmap : complexifyVec (M i) = complexifyVec (Matrix.vecMul u N) := by
      rw [hu]
    rw [complexify_vecMul] at hmap
    have hrow : complexify M i = Matrix.vecMul (fun j => (u j : ℂ)) (complexify N) := by
      simpa [complexify_apply, complexifyVec] using hmap
    rw [hrow]
    exact (mem_rowSpace_iff_exists_vecMul (complexify N) _).mpr
      ⟨fun j => (u j : ℂ), rfl⟩
  · rw [rowSpace, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change complexify N i ∈ rowSpace (complexify M)
    have hi : N i ∈ rowSpace M := by
      rw [h]
      exact Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨u, hu⟩ := (mem_rowSpace_iff_exists_vecMul M (N i)).mp hi
    have hmap : complexifyVec (N i) = complexifyVec (Matrix.vecMul u M) := by
      rw [hu]
    rw [complexify_vecMul] at hmap
    have hrow : complexify N i = Matrix.vecMul (fun j => (u j : ℂ)) (complexify M) := by
      simpa [complexify_apply, complexifyVec] using hmap
    rw [hrow]
    exact (mem_rowSpace_iff_exists_vecMul (complexify M) _).mpr
      ⟨fun j => (u j : ℂ), rfl⟩

/-- 两条秩条件在实行空间相同的两个行块之间等价。 -/
@[blueprint "observer.replace"
  (title := /-- 01.01.01 §3.2 行空间替换 -/)
  (statement := /-- 固定实矩阵 $A,C$，若 $\operatorname{row} L=\operatorname{row} L'$，则两条秩条件的合取对两块等价，行数可以不同。 -/)
  (proof := /-- 复化保持行空间相等。右乘 $A$ 及 $\lambda I-A$ 的像分别相等，加上相同行空间 $\operatorname{row}[CA;C]$ 后比较维数。 -/)
  (hasProof := true) (latexEnv := "proposition")]
theorem rankConditions_congr_of_rowSpace_eq {p n : ℕ} {qType qType' : Type*}
    [Fintype qType] [Fintype qType']
    (C : Matrix (Fin p) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    {L : Matrix qType (Fin n) ℝ} {L' : Matrix qType' (Fin n) ℝ}
    (hL : rowSpace L = rowSpace L') :
    (rankConditionA C A L ∧ rankConditionB C A L) ↔
      (rankConditionA C A L' ∧ rankConditionB C A L') := by
  classical
  let Cc := complexify C
  let Ac := complexify A
  let Lc := complexify L
  let Lc' := complexify L'
  have hrow : rowSpace Lc = rowSpace Lc' := rowSpace_complexify_eq_of_rowSpace_eq hL
  have hrowA : rowSpace (Lc * Ac) = rowSpace (Lc' * Ac) := rowSpace_mul_congr hrow Ac
  have hpen : ∀ z : ℂ,
      rowSpace (z • Lc - Lc * Ac) = rowSpace (z • Lc' - Lc' * Ac) :=
    fun z => rowSpace_pencil_congr hrow Ac z
  have hraw := rawConditions_congr
    (L := Lc) (L' := Lc') (A := Ac) (D := Matrix.fromRows (Cc * Ac) Cc) hrow hrowA hpen
  rw [rankConditionA_iff_complex, rankConditionB_iff_complex,
    rankConditionA_iff_complex, rankConditionB_iff_complex]
  exact hraw

theorem minOfNatSet_eq_top_iff (S : Set ℕ) :
    minOfNatSet S = ⊤ ↔ ¬ ∃ n, n ∈ S := by
  classical
  unfold minOfNatSet
  by_cases h : ∃ n, n ∈ S
  · simp [h]
  · simp [h]

theorem minOfNatSet_le {S : Set ℕ} (h : ∃ n, n ∈ S) {n : ℕ} (hn : n ∈ S) :
    minOfNatSet S ≤ (n : WithTop ℕ) := by
  classical
  unfold minOfNatSet
  rw [dif_pos h]
  exact_mod_cast Nat.find_min' h hn

theorem minOfNatSet_exists_mem (S : Set ℕ) (h : ∃ n, n ∈ S) :
    ∃ n, n ∈ S ∧ minOfNatSet S = (n : WithTop ℕ) := by
  classical
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  simp [minOfNatSet, h]

theorem qMin_eq_top_iff {n p r0 : ℕ} (D : SystemData n p r0) :
    qMin D = ⊤ ↔ ¬ ∃ q, Feasible D q := by
  classical
  simpa [qMin, feasibleRowCounts] using minOfNatSet_eq_top_iff (feasibleRowCounts D)

theorem qMin_le_of_feasible {n p r0 : ℕ} (D : SystemData n p r0) {q : ℕ}
    (h : Feasible D q) : qMin D ≤ (q : WithTop ℕ) := by
  classical
  unfold qMin
  exact minOfNatSet_le ⟨q, h⟩ h

theorem qMin_eq_find {n p r0 : ℕ} (D : SystemData n p r0)
    (h : ∃ q, Feasible D q) :
    qMin D = (firstFeasible D h : WithTop ℕ) := by
  classical
  simp [qMin, minOfNatSet, feasibleRowCounts, h, firstFeasible]

theorem feasible_firstFeasible {n p r0 : ℕ} (D : SystemData n p r0)
    (h : ∃ q, Feasible D q) : Feasible D (firstFeasible D h) := by
  classical
  exact Nat.find_spec h

/-- 行堆叠的秩不超过两块秩之和。 -/
theorem rank_fromRows_le {K : Type*} [Field K] {m m' n : Type*}
    [Fintype m] [Fintype m'] [Fintype n]
    (M : Matrix m n K) (N : Matrix m' n K) :
    (Matrix.fromRows M N).rank ≤ M.rank + N.rank := by
  rw [rank_eq_finrank_rowSpace, rank_eq_finrank_rowSpace, rank_eq_finrank_rowSpace,
    rowSpace_fromRows]
  have h := Submodule.finrank_sup_add_finrank_inf_eq (rowSpace M) (rowSpace N)
  have hinf : Module.finrank K ↥(rowSpace M ⊓ rowSpace N) ≤
      Module.finrank K ↥(rowSpace N) := Submodule.finrank_mono inf_le_right
  omega

/-- 在左侧补零行不改变秩。 -/
theorem rank_fromRows_zero_left {K : Type*} [Field K] {m n : Type*}
    [Fintype m] [Fintype n] (M : Matrix m n K) :
    (Matrix.fromRows (0 : Matrix (Fin 0) n K) M).rank = M.rank := by
  rw [rank_eq_finrank_rowSpace, rank_eq_finrank_rowSpace, rowSpace_fromRows,
    rowSpace_zero, bot_sup_eq]

theorem rowSpace_one_eq_top {n : ℕ} :
    rowSpace (1 : Matrix (Fin n) (Fin n) ℝ) = ⊤ := by
  apply Submodule.eq_of_le_of_finrank_eq le_top
  rw [← rank_eq_finrank_rowSpace, Matrix.rank_one, finrank_top]
  simp

end Q1.Observer.Model
