import Architect
import Q1.Observer.Subspace.Definitions
import Q1.Observer.Model.Proofs.ComplexKernel
import Q1.Observer.Model.Proofs.ComplexRank
import Q1.Observer.Model.Internal.RowSpace
import Q1.Observer.Model.Internal.Feasibility
import Q1.LinearAlgebra.ComplexificationPair
import Q1.LinearAlgebra.Compression.Proofs.Algebraic
import Q1.LinearAlgebra.Compression.Proofs.Spectral
import Q1.LinearAlgebra.RowPair.Internal.Projections

set_option maxHeartbeats 800000

/-!
# 实 `ValidRows` 与复压缩条件

先把 `ValidRows` 用 02.01.01 的 `rawAlgebraic/rawSpectral ↔ compressed` 引理写成
复化压缩块 `H=LN, H_A=LAN` 的形式；再证明它只依赖实行对子空间 `pairRowSpace H H_A`。
后者通过把行对子空间复化并投影到复谱空间得到。
-/

namespace Q1.Observer.Subspace

open Module Matrix
open Q1.LinearAlgebra.RowPair
open Q1.LinearAlgebra.RowCore
open Q1.LinearAlgebra.Compression
open Q1.Observer.Model

variable {n p r0 k : ℕ}

/-- 复化后的核空间条件。 -/
theorem complexify_kernel_range {m : ℕ} (D : SystemData m p r0)
    (N : Matrix (Fin m) (Fin k) ℝ)
    (hN : N.mulVecLin.range = (Matrix.fromRows (D.C * D.A) D.C).mulVecLin.ker) :
    (complexify N).mulVecLin.range =
      (Matrix.fromRows (complexify D.C * complexify D.A) (complexify D.C)).mulVecLin.ker := by
  have h := range_complexify_mulVecLin_eq_ker_complexify N
    (Matrix.fromRows (D.C * D.A) D.C) hN
  have hfrom : (Matrix.fromRows (D.C * D.A) D.C).map (algebraMap ℝ ℂ) =
      Matrix.fromRows (complexify D.C * complexify D.A) (complexify D.C) := by
    change complexify (Matrix.fromRows (D.C * D.A) D.C) = _
    rw [complexify_fromRows, complexify_mul]
  rw [hfrom] at h
  simpa [complexify] using h

/-- `ValidRows` 等价于复化压缩块的代数与谱条件。 -/
theorem validRows_iff_compressed_complex {m : ℕ} (D : SystemData m p r0)
    (N : Matrix (Fin m) (Fin k) ℝ)
    (hN : N.mulVecLin.range = (Matrix.fromRows (D.C * D.A) D.C).mulVecLin.ker)
    {r : ℕ} (R : Matrix (Fin r) (Fin m) ℝ) :
    ValidRows D r R ↔
      let L := complexify (Matrix.fromRows D.L0 R)
      compressedAlgebraic (L * complexify N)
          ((L * complexify D.A) * complexify N) ∧
        compressedSpectral (L * complexify N)
          ((L * complexify D.A) * complexify N) := by
  classical
  let Cc : Matrix (Fin p) (Fin m) ℂ := complexify D.C
  let Ac : Matrix (Fin m) (Fin m) ℂ := complexify D.A
  let Nc : Matrix (Fin m) (Fin k) ℂ := complexify N
  let Lc : Matrix (Fin r0 ⊕ Fin r) (Fin m) ℂ := complexify (Matrix.fromRows D.L0 R)
  let LAc : Matrix (Fin r0 ⊕ Fin r) (Fin m) ℂ := Lc * Ac
  have hNc : Nc.mulVecLin.range = (Matrix.fromRows (Cc * Ac) Cc).mulVecLin.ker :=
    complexify_kernel_range (m := m) D N hN
  have hA : rankConditionA D.C D.A (Matrix.fromRows D.L0 R) ↔
      Q1.LinearAlgebra.Compression.rawAlgebraic Cc (Cc * Ac) Lc LAc := by
    simpa [Cc, Ac, Lc, LAc, Q1.LinearAlgebra.Compression.rawAlgebraic,
      Q1.LinearAlgebra.RowCore.rawAlgebraic] using
      (rankConditionA_iff_complex D.C D.A (Matrix.fromRows D.L0 R))
  have hS : rankConditionB D.C D.A (Matrix.fromRows D.L0 R) ↔
      Q1.LinearAlgebra.Compression.rawSpectral Cc (Cc * Ac) Lc LAc := by
    simpa [Cc, Ac, Lc, LAc, Q1.LinearAlgebra.Compression.rawSpectral,
      Q1.LinearAlgebra.RowCore.rawSpectral] using
      (rankConditionB_iff_complex D.C D.A (Matrix.fromRows D.L0 R))
  have hAb : Q1.LinearAlgebra.Compression.rawAlgebraic Cc (Cc * Ac) Lc LAc ↔
      compressedAlgebraic (Lc * Nc) (LAc * Nc) :=
    rawAlgebraic_iff_compressed Cc (Cc * Ac) Lc LAc Nc hNc
  have hSb : Q1.LinearAlgebra.Compression.rawSpectral Cc (Cc * Ac) Lc LAc ↔
      compressedSpectral (Lc * Nc) (LAc * Nc) :=
    rawSpectral_iff_pointwiseRank Cc (Cc * Ac) Lc LAc Nc hNc
  constructor
  · rintro ⟨hAv, hSv⟩
    exact ⟨hAb.mp (hA.mp hAv), hSb.mp (hS.mp hSv)⟩
  · rintro ⟨hAc, hSc⟩
    exact ⟨hA.mpr (hAb.mpr hAc), hS.mpr (hSb.mpr hSc)⟩

/-- 由实行对空间相等，得到复化行对空间相等。 -/
theorem pairRowSpace_complexify_eq {q q' : Type*} [Fintype q] [Fintype q'] {k' : ℕ}
    {H HA : Matrix q (Fin k') ℝ} {H' HA' : Matrix q' (Fin k') ℝ}
    (hW : pairRowSpace H HA = pairRowSpace H' HA') :
    pairRowSpace (complexify H) (complexify HA) =
      pairRowSpace (complexify H') (complexify HA') := by
  have hsub := congrArg
    (fun S : Submodule ℝ ((Fin k' → ℝ) × (Fin k' → ℝ)) =>
      Q1.LinearAlgebra.Complexification.complexifySubmodule S) hW
  have hmap := congrArg
    (fun S : Submodule ℂ (Q1.LinearAlgebra.Complexification
      ((Fin k' → ℝ) × (Fin k' → ℝ))) =>
      S.map (Q1.LinearAlgebra.Complexification.rowPairComplexEquiv
        (ι := Fin k')).toLinearMap) hsub
  simpa [Q1.LinearAlgebra.Complexification.map_complexifySubmodule_pairRowSpace,
    complexify] using hmap

/-- 实 `ValidRows` 只依赖压缩后的实行对子空间。 -/
theorem validRows_congr_of_pairRowSpace_eq {m : ℕ} (D : SystemData m p r0)
    (N : Matrix (Fin m) (Fin k) ℝ)
    (hN : N.mulVecLin.range = (Matrix.fromRows (D.C * D.A) D.C).mulVecLin.ker)
    {r r' : ℕ} (R : Matrix (Fin r) (Fin m) ℝ) (R' : Matrix (Fin r') (Fin m) ℝ)
    (hW : pairRowSpace (Matrix.fromRows D.L0 R * N)
            (Matrix.fromRows D.L0 R * D.A * N) =
          pairRowSpace (Matrix.fromRows D.L0 R' * N)
            (Matrix.fromRows D.L0 R' * D.A * N)) :
    ValidRows D r R ↔ ValidRows D r' R' := by
  classical
  rw [validRows_iff_compressed_complex D N hN R,
    validRows_iff_compressed_complex D N hN R']
  let L : Matrix (Fin r0 ⊕ Fin r) (Fin m) ℝ := Matrix.fromRows D.L0 R
  let L' : Matrix (Fin r0 ⊕ Fin r') (Fin m) ℝ := Matrix.fromRows D.L0 R'
  let H : Matrix (Fin r0 ⊕ Fin r) (Fin k) ℝ := L * N
  let HA : Matrix (Fin r0 ⊕ Fin r) (Fin k) ℝ := L * D.A * N
  let H' : Matrix (Fin r0 ⊕ Fin r') (Fin k) ℝ := L' * N
  let HA' : Matrix (Fin r0 ⊕ Fin r') (Fin k) ℝ := L' * D.A * N
  have hW' : pairRowSpace H HA = pairRowSpace H' HA' := by simpa [L, L', H, HA, H', HA'] using hW
  let Hc : Matrix (Fin r0 ⊕ Fin r) (Fin k) ℂ := complexify H
  let HAc : Matrix (Fin r0 ⊕ Fin r) (Fin k) ℂ := complexify HA
  let Hc' : Matrix (Fin r0 ⊕ Fin r') (Fin k) ℂ := complexify H'
  let HAc' : Matrix (Fin r0 ⊕ Fin r') (Fin k) ℂ := complexify HA'
  have hWc : pairRowSpace Hc HAc = pairRowSpace Hc' HAc' :=
    by simpa [Hc, HAc, Hc', HAc'] using pairRowSpace_complexify_eq hW'
  have hrowH : rowSpace Hc = rowSpace Hc' := by
    have h := congrArg (fun S => pi1 S) hWc
    simpa [pi1_pairRowSpace] using h
  have hrowHA : rowSpace HAc = rowSpace HAc' := by
    have h := congrArg (fun S => pi2 S) hWc
    simpa [pi2_pairRowSpace] using h
  have hrowPen : ∀ lam : ℂ,
      rowSpace (pencil Hc HAc lam) = rowSpace (pencil Hc' HAc' lam) := by
    intro lam
    have h := congrArg (fun S => piLam lam S) hWc
    simpa [piLam_pairRowSpace, pencil] using h
  have hAc : compressedAlgebraic Hc HAc ↔ compressedAlgebraic Hc' HAc' := by
    rw [compressedAlgebraic_iff_rowSpace, compressedAlgebraic_iff_rowSpace, hrowHA, hrowH]
  have hSc : compressedSpectral Hc HAc ↔ compressedSpectral Hc' HAc' := by
    constructor
    · intro hs lam
      have hlam := hs lam
      rw [rank_eq_finrank_rowSpace (pencil Hc HAc lam),
        rank_eq_finrank_rowSpace Hc] at hlam
      rw [rank_eq_finrank_rowSpace (pencil Hc' HAc' lam),
        rank_eq_finrank_rowSpace Hc', ← hrowPen lam, ← hrowH]
      exact hlam
    · intro hs lam
      have hlam := hs lam
      rw [rank_eq_finrank_rowSpace (pencil Hc' HAc' lam),
        rank_eq_finrank_rowSpace Hc'] at hlam
      rw [rank_eq_finrank_rowSpace (pencil Hc HAc lam),
        rank_eq_finrank_rowSpace Hc, hrowPen lam, hrowH]
      exact hlam
  have hHc : Hc = complexify L * complexify N := by
    change complexify (L * N) = complexify L * complexify N
    exact complexify_mul L N
  have hHAc : HAc = (complexify L * complexify D.A) * complexify N := by
    change complexify (L * D.A * N) = (complexify L * complexify D.A) * complexify N
    rw [complexify_mul (L * D.A) N, complexify_mul L D.A]
  have hHc' : Hc' = complexify L' * complexify N := by
    change complexify (L' * N) = complexify L' * complexify N
    exact complexify_mul L' N
  have hHAc' : HAc' = (complexify L' * complexify D.A) * complexify N := by
    change complexify (L' * D.A * N) = (complexify L' * complexify D.A) * complexify N
    rw [complexify_mul (L' * D.A) N, complexify_mul L' D.A]
  dsimp only
  rw [← hHc, ← hHAc, ← hHc', ← hHAc']
  exact and_congr hAc hSc

end Q1.Observer.Subspace
