import Architect
import Q1.ControlTheory.Observability.Definitions
import Q1.LinearAlgebra.RowSpace.Actions

/-! 单调滤过在第 n 步稳定，从而得到右乘 A 的不变性。 -/
namespace Q1.ControlTheory.Observability
open Matrix
open Q1.LinearAlgebra.RowCore
variable {K : Type*} [Field K]

open Q1.LinearAlgebra.RowSpace

theorem obsStage_mono {n p : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (C : Matrix (Fin p) (Fin n) K) : Monotone (obsStage A C) := by
  apply monotone_nat_of_le_succ
  intro i
  induction i with
  | zero => exact bot_le
  | succ i ih =>
      exact sup_le_sup_left (Submodule.map_mono ih) _

theorem obsStage_one {n p : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (C : Matrix (Fin p) (Fin n) K) :
    obsStage A C 1 = rowSpace C := by
  simp [obsStage]

/-- 若某一步稳定，则以后都稳定。 -/
theorem obsStage_stable_of_eq {n p : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (C : Matrix (Fin p) (Fin n) K) {i : ℕ}
    (h : obsStage A C i = obsStage A C (i + 1)) :
    ∀ j ≥ i, obsStage A C j = obsStage A C (j + 1) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
      calc
        obsStage A C (j + 1)
            = rowSpace C ⊔ (obsStage A C j).map (Matrix.vecMulLinear A) := rfl
        _ = rowSpace C ⊔ (obsStage A C (j + 1)).map (Matrix.vecMulLinear A) := by rw [ih]
        _ = obsStage A C (j + 1 + 1) := rfl

/-- 环境维数为 `n` 时，第 `n` 步后的滤过已经稳定。 -/
@[blueprint "control.stable"
  (title := /-- 01.01.01 §4.7 滤过稳定 -/)
  (statement := /-- 任意域上 $V_n=V_{n+1}$。 -/)
  (proof := /-- 滤过递增，连续两层相等时由递推永远稳定，否则前 $n$ 次严格增长已达到环境维数。 -/)
  (hasProof := true) (latexEnv := "theorem")]
theorem obsStage_stable {n p : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (C : Matrix (Fin p) (Fin n) K) :
    obsStage A C n = obsStage A C (n + 1) := by
  classical
  let S := obsStage A C
  by_contra hne
  have hlt : ∀ i ≤ n, S i < S (i + 1) := by
    intro i hi
    have hle := obsStage_mono A C (Nat.le_succ i)
    refine lt_of_le_of_ne hle ?_
    intro heq
    apply hne
    exact (obsStage_stable_of_eq A C heq) n hi
  have hfin (i : ℕ) (hi : i ≤ n) : i ≤ Module.finrank K ↥(S i) := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
        have hlti := hlt i (by omega)
        have hf := Submodule.finrank_lt_finrank_of_lt hlti
        have hile := ih (by omega)
        omega
  have hn := hfin n le_rfl
  have hstrict := Submodule.finrank_lt_finrank_of_lt (hlt n le_rfl)
  have hS : n + 1 ≤ Module.finrank K ↥(S (n + 1)) := by omega
  have hle : Module.finrank K ↥(S (n + 1)) ≤ Module.finrank K (Fin n → K) :=
    Submodule.finrank_le _
  have hdim : Module.finrank K (Fin n → K) = n := by simp
  omega

/-- 第 `j` 步滤过等于前 `j` 个可观测块的行空间上确界。 -/
theorem obsStage_eq_iSup {n p : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (C : Matrix (Fin p) (Fin n) K) (j : ℕ) :
    obsStage A C j = ⨆ i : Fin j, rowSpace (C * A ^ (i : ℕ)) := by
  induction j with
  | zero => simp [obsStage]
  | succ j ih =>
      rw [obsStage, ih, Submodule.map_iSup]
      apply le_antisymm
      · apply sup_le
        · have h0 := le_iSup (fun i : Fin (j + 1) => rowSpace (C * A ^ (i : ℕ))) 0
          simpa using h0
        · apply iSup_le
          intro i
          have hcomp :
              (rowSpace (C * A ^ (i : ℕ))).map (Matrix.vecMulLinear A)
                = rowSpace (C * A ^ ((i : ℕ) + 1)) := by
            rw [← rowSpace_mul_eq_map, Matrix.mul_assoc, ← pow_succ]
          rw [hcomp]
          exact le_iSup (fun l : Fin (j + 1) => rowSpace (C * A ^ (l : ℕ))) i.succ
      · apply iSup_le
        intro i
        refine Fin.cases ?_ (fun l => ?_) i
        · change rowSpace (C * A ^ (0 : ℕ)) ≤ _
          simpa using (le_sup_left : rowSpace C ≤
            rowSpace C ⊔ (⨆ l : Fin j, rowSpace (C * A ^ ((l : ℕ) + 1))))
        · change rowSpace (C * A ^ ((l : ℕ) + 1)) ≤ _
          rw [pow_succ, ← Matrix.mul_assoc, rowSpace_mul_eq_map]
          exact le_sup_of_le_right
            (le_iSup (fun i : Fin j => (rowSpace (C * A ^ (i : ℕ))).map (Matrix.vecMulLinear A)) l)

/-- 可观测块行矩阵的行空间等于前 `n` 个可观测块的行空间上确界。 -/
theorem observableRowSpace_eq_iSup {n p : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (C : Matrix (Fin p) (Fin n) K) :
    observableRowSpace A C = ⨆ i : Fin n, rowSpace (C * A ^ (i : ℕ)) := by
  classical
  rw [observableRowSpace]
  apply le_antisymm
  · rw [rowSpace, Submodule.span_le]
    rintro _ ⟨⟨k, i⟩, rfl⟩
    exact (le_iSup (fun l : Fin n => rowSpace (C * A ^ (l : ℕ))) k)
      (Submodule.subset_span ⟨i, rfl⟩)
  · apply iSup_le
    intro k
    rw [rowSpace, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨(k, i), rfl⟩

theorem observableRowSpace_eq_obsStage {n p : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (C : Matrix (Fin p) (Fin n) K) :
    observableRowSpace A C = obsStage A C n := by
  rw [observableRowSpace_eq_iSup, obsStage_eq_iSup]

@[blueprint "control.invariant"
  (title := /-- 01.01.01 §4.7 右作用不变性 -/)
  (statement := /-- 任意域上 $\mathcal O_C A\subseteq\mathcal O_C$。 -/)
  (proof := /-- 把前 $n$ 个幂次的行张成空间识别为 $V_n$，右乘的像包含于 $V_{n+1}=V_n$。 -/)
  (hasProof := true) (latexEnv := "theorem")]
theorem observableRowSpace_invariant {n p : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (C : Matrix (Fin p) (Fin n) K) :
    (observableRowSpace A C).map (Matrix.vecMulLinear A) ≤ observableRowSpace A C := by
  rw [observableRowSpace_eq_obsStage]
  have hstable := obsStage_stable A C
  have hle : (obsStage A C n).map (Matrix.vecMulLinear A) ≤ obsStage A C (n + 1) := by
    rw [obsStage]
    exact le_sup_right
  rw [← hstable] at hle
  exact hle

theorem generator_le_observableRowSpace {n p : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin p) (Fin n) K) :
    rowSpace C ≤ observableRowSpace A C := by
  rw [observableRowSpace_eq_obsStage]
  calc
    rowSpace C = obsStage A C 1 := (obsStage_one A C).symm
    _ ≤ obsStage A C n := obsStage_mono A C hn

end Q1.ControlTheory.Observability
