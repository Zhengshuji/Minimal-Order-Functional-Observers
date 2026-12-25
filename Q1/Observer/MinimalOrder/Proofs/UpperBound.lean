import Architect
import Q1.Observer.MinimalOrder.Statements
import Q1.Observer.Subspace.Proofs.ValidRows
import Q1.Observer.Subspace.Proofs.MinRelative
import Q1.LinearAlgebra.ComplexificationPair
import Q1.LinearAlgebra.RealComplexRank
import Q1.LinearAlgebra.RowPair.Structure
import Q1.LinearAlgebra.Compression.Proofs.Algebraic
import Q1.LinearAlgebra.Compression.Proofs.Spectral
import Q1.LinearAlgebra.RowSpace.Actions

/-!
# 02.04.01 §3.2 结构上界

给定实系统数据与一个可行自由行块，把压缩后的实 `W` 复化；复化不改变维数，
且 `ValidRows` 给出复压缩块上的代数/谱条件，从而 `π₁(W)=π₂(W)`。于是
`dim W ≤ 2 dim π₁(W) ≤ 2 dim row(A N)`，再与
`minFreeRows = minRelativeDim` 结合即得 `t_min ≤ 2ℓ`。
-/

namespace Q1.Observer.MinimalOrder

open Module Matrix
open Q1.LinearAlgebra.RowPair
open Q1.LinearAlgebra.RowCore
open Q1.LinearAlgebra.Compression
open Q1.Observer.Model
open Q1.Observer.Subspace

/-- 实行空间复化后的复维数等于原实维数。 -/
theorem finrank_rowSpace_complexify_eq {q : Type*} [Fintype q] {k : ℕ}
    (M : Matrix q (Fin k) ℝ) :
    Module.finrank ℂ ↥(rowSpace (complexify M)) =
      Module.finrank ℝ ↥(rowSpace M) := by
  rw [← rank_eq_finrank_rowSpace (M := complexify M),
    ← rank_eq_finrank_rowSpace (M := M)]
  exact Q1.LinearAlgebra.RealComplexRank.rank_map_ofReal M

/-- 实行对空间复化后的复维数等于原实维数。 -/
theorem finrank_pairRowSpace_complexify_eq {q : Type*} [Fintype q] {k : ℕ}
    (H HA : Matrix q (Fin k) ℝ) :
    Module.finrank ℂ ↥(pairRowSpace (complexify H) (complexify HA)) =
      Module.finrank ℝ ↥(pairRowSpace H HA) := by
  let e := Q1.LinearAlgebra.Complexification.rowPairComplexEquiv (ι := Fin k)
  have hmap := Q1.LinearAlgebra.Complexification.map_complexifySubmodule_pairRowSpace
    (q := q) (k := Fin k) H HA
  have hmap' : (Q1.LinearAlgebra.Complexification.complexifySubmodule
        (pairRowSpace H HA)).map e.toLinearMap =
      pairRowSpace (complexify H) (complexify HA) := by
    simpa [complexify, e] using hmap
  rw [← hmap']
  exact (LinearEquiv.finrank_map_eq e
    (Q1.LinearAlgebra.Complexification.complexifySubmodule (pairRowSpace H HA))).trans
    (Q1.LinearAlgebra.Complexification.finrank_complexifySubmodule (pairRowSpace H HA))

/-- 02.04.01 §3.2：存在可行设计时 `t_min ≤ 2ℓ`，`ℓ = dim row(A N)`。 -/
@[blueprint "minimal.upperBound"
  (title := /-- 02.04.01 §3.2 结构上界 -/)
  (statement := /-- 若 $N$ 的列张成 $\ker[CA;C]$ 且存在可行设计，则 $t_{\min}\le2\ell$，其中 $\ell=\dim\operatorname{row}(AN)$。 -/)
  (proof := /-- 取首个可行设计的自由块并复化其压缩行对空间；复化保持维数，ValidRows 的复谱条件给出 $W$ 的投影等式，因而维数不超过 $2\ell$。再结合 minFreeRows = minRelativeDim。 -/)
  (hasProof := true) (latexEnv := "claim")]
theorem tMin_le_two_ell {n p r0 k : ℕ} (D : SystemData n p r0)
    (N : Matrix (Fin n) (Fin k) ℝ)
    (hN : N.mulVecLin.range = (Matrix.fromRows (D.C * D.A) D.C).mulVecLin.ker)
    (h : ∃ q, Feasible D q) :
    tMin D ≤
      ((2 * Module.finrank ℝ ↥(rowSpace (D.A * N)) : ℕ) : WithTop ℕ) := by
  classical
  let q0 := firstFeasible D h
  let r := q0 - r0
  have hFeas : Feasible D q0 := feasible_firstFeasible D h
  obtain ⟨R, hRvalid⟩ := hFeas.2
  let L := Matrix.fromRows D.L0 R
  let H := L * N
  let HA := L * D.A * N
  let Lc := complexify L
  let Ac := complexify D.A
  let Nc := complexify N
  let Hc := Lc * Nc
  let HAc := Lc * Ac * Nc
  let W := pairRowSpace H HA
  let Wc := pairRowSpace Hc HAc
  have hcond := (validRows_iff_compressed_complex D N hN R).mp hRvalid
  have hcond' : compressedAlgebraic Hc HAc ∧ compressedSpectral Hc HAc := by
    simpa [Hc, HAc, Lc, Ac, Nc, L] using hcond
  have hHc : Hc = complexify H := by
    change complexify L * complexify N = complexify (L * N)
    exact (complexify_mul L N).symm
  have hHAc : HAc = complexify HA := by
    change (complexify L * complexify D.A) * complexify N = complexify (L * D.A * N)
    rw [complexify_mul (L * D.A) N, complexify_mul L D.A]
  have hpi_le : pi2 Wc ≤ pi1 Wc := by
    rw [pi2_pairRowSpace, pi1_pairRowSpace]
    exact (compressedAlgebraic_iff_rowSpace Hc HAc).mp hcond'.1
  have h12 : pi1 Wc = pi2 Wc := by
    apply pi1_eq_pi2_of_spectral hpi_le
    rw [piLam_zero, pi2_pairRowSpace, pi1_pairRowSpace]
    have h0 := hcond'.2 0
    rw [show pencil Hc HAc 0 = -HAc by simp [pencil]] at h0
    rw [Q1.LinearAlgebra.Compression.rank_neg_eq] at h0
    rw [rank_eq_finrank_rowSpace HAc, rank_eq_finrank_rowSpace Hc] at h0
    exact h0
  have hdimWc : Module.finrank ℂ ↥Wc = Module.finrank ℝ ↥W := by
    have hWceq : Wc = pairRowSpace (complexify H) (complexify HA) := by
      simp [Wc, hHc, hHAc]
    rw [hWceq]
    exact finrank_pairRowSpace_complexify_eq H HA
  have hWc_le : Module.finrank ℂ ↥Wc ≤
      2 * Module.finrank ℂ ↥(pi1 Wc) :=
    Q1.LinearAlgebra.RowPair.Structure.finrank_le_two_mul_of_pi1_eq_pi2 Wc h12
  have hpi_bound : Module.finrank ℂ ↥(pi1 Wc) ≤
      Module.finrank ℝ ↥(rowSpace (D.A * N)) := by
    calc Module.finrank ℂ ↥(pi1 Wc)
        = Module.finrank ℂ ↥(pi2 Wc) := by rw [h12]
      _ = Module.finrank ℝ ↥(rowSpace HA) := by
          rw [pi2_pairRowSpace, hHAc]
          exact finrank_rowSpace_complexify_eq HA
      _ ≤ Module.finrank ℝ ↥(rowSpace (D.A * N)) := by
          apply Submodule.finrank_mono
          have hrow := Q1.LinearAlgebra.RowCore.rowSpace_mul_le L (D.A * N)
          simpa [HA, Matrix.mul_assoc] using hrow
  have hWbound : Module.finrank ℝ ↥W ≤
      2 * Module.finrank ℝ ↥(rowSpace (D.A * N)) := by
    calc Module.finrank ℝ ↥W = Module.finrank ℂ ↥Wc := hdimWc.symm
      _ ≤ 2 * Module.finrank ℂ ↥(pi1 Wc) := hWc_le
      _ ≤ 2 * Module.finrank ℝ ↥(rowSpace (D.A * N)) :=
          Nat.mul_le_mul_left 2 hpi_bound
  let t := relativeDimension (K := ℝ) (fixedRowPairSpace (K := ℝ) D.L0 N D.A) W
  have htS : t ∈ {t : ℕ | ∃ (r : ℕ) (R : Matrix (Fin r) (Fin n) ℝ),
      ValidRows D r R ∧ relativeDimension (K := ℝ)
          (fixedRowPairSpace (K := ℝ) D.L0 N D.A)
          (compressedPairSpace (K := ℝ) (Matrix.fromRows D.L0 R) N D.A) = t} := by
    refine ⟨r, R, hRvalid, ?_⟩
    rfl
  have hminle : minRelativeDim D N ≤ (t : WithTop ℕ) :=
    minOfNatSet_le ⟨t, htS⟩ htS
  have ht_le : t ≤ 2 * Module.finrank ℝ ↥(rowSpace (D.A * N)) := by
    have hsub : t ≤ Module.finrank ℝ ↥W := Nat.sub_le _ _
    omega
  rw [show tMin D = minRelativeDim D N from minFreeRows_eq_minRelativeDim D N hN]
  exact hminle.trans (by exact_mod_cast ht_le)

example : tMin_le_two_ell_statement := @tMin_le_two_ell

end Q1.Observer.MinimalOrder
