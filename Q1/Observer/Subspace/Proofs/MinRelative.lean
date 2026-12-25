import Architect
import Q1.Observer.Subspace.Statements
import Q1.Observer.Subspace.Proofs.Quotient
import Q1.Observer.Subspace.Proofs.ValidRows

/-!
# 02.03.01 §3.8 最小相对维数

存在可行设计时，把最小行数 `q_min` 的自由部分 `q_min - r₀` 记为 `rmin`：
一侧由夹逼给出 `minRelativeDim ≤ rmin`；另一侧对任意有效 `R` 用
`sandwich_converse` 把它压到与相对维数相同的行数，再由 `ValidRows` 的
行对空间同余引理保证压缩后的自由行块仍然有效。
-/

namespace Q1.Observer.Subspace

open Module Matrix
open Q1.LinearAlgebra.RowPair
open Q1.LinearAlgebra.RowCore
open Q1.Observer.Model

variable {n p r0 k : ℕ}

/-- 存在某个可行总行数 ↔ 存在某个有效自由行块。 -/
theorem feasible_iff_exists_validRows (D : SystemData n p r0) :
    (∃ q, Feasible D q) ↔
      ∃ (r : ℕ) (R : Matrix (Fin r) (Fin n) ℝ), ValidRows D r R := by
  constructor
  · rintro ⟨q, hq, R, hR⟩
    exact ⟨q - r0, R, hR⟩
  · rintro ⟨r, R, hR⟩
    refine ⟨r0 + r, ?_⟩
    refine ⟨by omega, ?_⟩
    have hsub : (r0 + r) - r0 = r := by omega
    rw [hsub]
    exact ⟨R, hR⟩

/-- 02.03.01 §3.8：最小相对维数等于最小自由行数。 -/
@[blueprint "subspace.minRelativeDim"
  (title := /-- 02.03.01 §3.8 最小相对维数 -/)
  (statement := /-- 若 $N$ 的列张成 $\ker[CA;C]$，则 $\min\{t(W):W\text{ 可行}\}=q_{\min}-r_0$；无可行设计时两边均取 $+\infty$。 -/)
  (proof := /-- 存在可行设计时，夹逼给出上界；对任意有效自由块，用可实现性反定理把自由行数化为相对维数 t(W)，再用 ValidRows 的行对空间同余引理保持有效性。空集情形由 qMin 与 minRelativeDim 同为 ⊤ 得到。 -/)
  (hasProof := true) (latexEnv := "claim")]
theorem minFreeRows_eq_minRelativeDim {n p r0 k : ℕ} (D : SystemData n p r0)
    (N : Matrix (Fin n) (Fin k) ℝ)
    (hN : N.mulVecLin.range = (Matrix.fromRows (D.C * D.A) D.C).mulVecLin.ker) :
    minFreeRows D = minRelativeDim D N := by
  classical
  by_cases hT : ∃ q, Feasible D q
  · let q0 := firstFeasible D hT
    let rmin := q0 - r0
    have hqmin : qMin D = (q0 : WithTop ℕ) := qMin_eq_find D hT
    have hFeas : Feasible D q0 := feasible_firstFeasible D hT
    have hr0le : r0 ≤ q0 := hFeas.1
    have hminFree : minFreeRows D = (rmin : WithTop ℕ) := by
      unfold minFreeRows
      rw [hqmin]
      exact (WithTop.coe_sub (a := q0) (b := r0)).symm
    let S : Set ℕ :=
      { t : ℕ | ∃ (r : ℕ) (R : Matrix (Fin r) (Fin n) ℝ),
          ValidRows D r R ∧
            relativeDimension (K := ℝ)
                (fixedRowPairSpace (K := ℝ) D.L0 N D.A)
                (compressedPairSpace (K := ℝ) (Matrix.fromRows D.L0 R) N D.A) = t }
    have hminRelDef : minRelativeDim D N = minOfNatSet S := rfl
    obtain ⟨R0, hR0⟩ := hFeas.2
    let W0R : Submodule ℝ ((Fin k → ℝ) × (Fin k → ℝ)) :=
      compressedPairSpace (K := ℝ) (Matrix.fromRows D.L0 R0) N D.A
    let t0 : ℕ := relativeDimension (K := ℝ)
      (fixedRowPairSpace (K := ℝ) D.L0 N D.A) W0R
    have ht0S : t0 ∈ S := ⟨rmin, R0, hR0, rfl⟩
    have hSne : ∃ n, n ∈ S := ⟨t0, ht0S⟩
    have hUp : minRelativeDim D N ≤ (rmin : WithTop ℕ) := by
      rw [hminRelDef]
      have hle := minOfNatSet_le hSne ht0S
      have hs := sandwich (K := ℝ) D.L0 R0 N D.A
      have hfin := Submodule.finrank_mono hs.1
      have ht0le : t0 ≤ rmin := by
        dsimp [t0, W0R, relativeDimension, rmin]
        omega
      exact le_trans hle (by exact_mod_cast ht0le)
    have hLow : ∀ t : ℕ, t ∈ S → rmin ≤ t := by
      rintro t ⟨r, R, hRvalid, ht⟩
      let W : Submodule ℝ ((Fin k → ℝ) × (Fin k → ℝ)) :=
        compressedPairSpace (K := ℝ) (Matrix.fromRows D.L0 R) N D.A
      have hs := sandwich (K := ℝ) D.L0 R N D.A
      let r' : ℕ := relativeDimension (K := ℝ)
        (fixedRowPairSpace (K := ℝ) D.L0 N D.A) W
      have hr'eq : r' = t := ht
      have hdim : Module.finrank ℝ ↥W ≤
          Module.finrank ℝ ↥(fixedRowPairSpace (K := ℝ) D.L0 N D.A) + r' := by
        have hfin := Submodule.finrank_mono hs.1
        dsimp [r', relativeDimension]
        omega
      obtain ⟨R', hR'⟩ :=
        sandwich_converse (K := ℝ) D.L0 N D.A W hs.1 hs.2.1 hdim
      have hvalid' : ValidRows D r' R' := by
        have hW' : pairRowSpace (Matrix.fromRows D.L0 R' * N)
              (Matrix.fromRows D.L0 R' * D.A * N) =
            pairRowSpace (Matrix.fromRows D.L0 R * N)
              (Matrix.fromRows D.L0 R * D.A * N) := by
          simpa [W, compressedPairSpace] using hR'
        exact (validRows_congr_of_pairRowSpace_eq D N hN R' R hW').mpr hRvalid
      have hFeas' : Feasible D (r0 + r') := by
        refine ⟨by omega, ?_⟩
        have hsub : (r0 + r') - r0 = r' := by omega
        rw [hsub]
        exact ⟨R', hvalid'⟩
      have hqle : (q0 : WithTop ℕ) ≤ ((r0 + r') : WithTop ℕ) := by
        simpa [hqmin] using qMin_le_of_feasible D hFeas'
      have hqleraw : q0 ≤ r0 + r' := by exact_mod_cast hqle
      have hrm : rmin ≤ r' := by dsimp [rmin]; omega
      rwa [hr'eq] at hrm
    have hLower : (rmin : WithTop ℕ) ≤ minOfNatSet S := by
      obtain ⟨tstar, htstarS, hminEq⟩ := minOfNatSet_exists_mem S hSne
      rw [hminEq]
      exact_mod_cast hLow tstar htstarS
    have hUp' : minOfNatSet S ≤ (rmin : WithTop ℕ) := by
      rw [← hminRelDef]
      exact hUp
    rw [hminFree, hminRelDef]
    exact le_antisymm hLower hUp'
  · have hqmin : qMin D = ⊤ := (qMin_eq_top_iff D).mpr hT
    have hminFree : minFreeRows D = ⊤ := by
      simp [minFreeRows, hqmin]
    have hminRelTop : minRelativeDim D N = ⊤ := by
      unfold minRelativeDim
      rw [minOfNatSet_eq_top_iff]
      rintro ⟨t, r, R, hR, _ht⟩
      exact hT ((feasible_iff_exists_validRows D).mpr ⟨r, R, hR⟩)
    rw [hminFree, hminRelTop]

example : minFreeRows_eq_minRelativeDim_statement := @minFreeRows_eq_minRelativeDim

end Q1.Observer.Subspace
