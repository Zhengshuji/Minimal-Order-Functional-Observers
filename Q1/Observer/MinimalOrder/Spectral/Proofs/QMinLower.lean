import Architect
import Q1.Observer.MinimalOrder.Spectral.Statements
import Q1.Observer.MinimalOrder.Spectral.Proofs.LowerBound
import Q1.Observer.MinimalOrder.Spectral.Proofs.Bridge
import Q1.Observer.MinimalOrder.Spectral.Proofs.Tightness
import Q1.Observer.Subspace.Proofs.ValidRows
import Q1.Observer.Subspace.Proofs.MinRelative

/-!
# 02.04.02 §3.2 谱下界的最小阶形式

对任意有效自由行块，把它实现的实压缩空间 `W` 与其复化 `pairComplex W` 对齐；
`ValidRows` 的复压缩条件给出谱下界条件，于是
`a+1-s₀ ≤ dim W - s₀ ≤ r`。对首个可行自由行数取 `r=q₀-r₀` 即得
`q₀ ≥ r₀+a+1-s₀`；无可行设计时 `qMin=⊤`，结论平凡。
-/

namespace Q1.Observer.MinimalOrder.Spectral

open Module Matrix
open Q1.LinearAlgebra.RowPair
open Q1.LinearAlgebra.RowCore
open Q1.LinearAlgebra.Compression
open Q1.Observer.Model
open Q1.Observer.Subspace
open Q1.LinearAlgebra.Complexification
open Q1.LinearAlgebra.RealPairComplex

/-- 02.04.02 §3.2：谱下界的最小阶形式。 -/
@[blueprint "spectral.qMinLowerBound"
  (title := /-- 02.04.02 §3.2 谱下界（最小阶） -/)
  (statement := /-- 若 $N$ 的列张成 $\ker[CA;C]$ 且 $W_0\ne0$，则 $q_{\min}\ge r_0+a+1-s_0$，其中 $a=\dim(\pi_1W_0+\pi_2W_0)$、$s_0=\dim W_0$。 -/)
  (proof := /-- 对任意有效自由行块 $R$，其压缩空间 W 的复化满足谱条件；由实空间谱下界得 $a+1-s_0\le\dim W-s_0\le r$。取首个可行自由块并令 $r=q_0-r_0$ 即得。 -/)
  (hasProof := true) (latexEnv := "proposition")]
theorem qMin_spectral_lower_bound {n p r0 k : ℕ} (D : SystemData n p r0)
    (N : Matrix (Fin n) (Fin k) ℝ)
    (hN : N.mulVecLin.range = (Matrix.fromRows (D.C * D.A) D.C).mulVecLin.ker)
    (hW0 : fixedRowPairSpace (K := ℝ) D.L0 N D.A ≠ ⊥) :
    (((r0 + (targetDimension (K := ℝ) (fixedRowPairSpace (K := ℝ) D.L0 N D.A) + 1 -
      fixedDimension (K := ℝ) (fixedRowPairSpace (K := ℝ) D.L0 N D.A))) : ℕ) : WithTop ℕ) ≤
      qMin D := by
  classical
  let W0 : Submodule ℝ ((Fin k → ℝ) × (Fin k → ℝ)) :=
    fixedRowPairSpace (K := ℝ) D.L0 N D.A
  have hW0' : W0 ≠ ⊥ := by simpa [W0] using hW0
  have hrow : ∀ (r : ℕ) (R : Matrix (Fin r) (Fin n) ℝ), ValidRows D r R →
      targetDimension (K := ℝ) W0 + 1 - fixedDimension (K := ℝ) W0 ≤ r := by
    intro r R hVR
    let L := Matrix.fromRows D.L0 R
    let H := L * N
    let HA := L * D.A * N
    let W : Submodule ℝ ((Fin k → ℝ) × (Fin k → ℝ)) := pairRowSpace H HA
    letI : Module ℂ
        (Q1.LinearAlgebra.Complexification (Fin k → ℝ) ×
          Q1.LinearAlgebra.Complexification (Fin k → ℝ)) := Prod.instModule
    have hcond := (validRows_iff_compressed_complex D N hN R).mp hVR
    have hHc : H.map (algebraMap ℝ ℂ) = complexify L * complexify N := by
      change complexify (L * N) = complexify L * complexify N
      exact complexify_mul L N
    have hHAc : HA.map (algebraMap ℝ ℂ) = (complexify L * complexify D.A) * complexify N := by
      change complexify (L * D.A * N) =
        (complexify L * complexify D.A) * complexify N
      rw [complexify_mul (L * D.A) N, complexify_mul L D.A]
    have hcond' : compressedAlgebraic (H.map (algebraMap ℝ ℂ)) (HA.map (algebraMap ℝ ℂ)) ∧
        compressedSpectral (H.map (algebraMap ℝ ℂ)) (HA.map (algebraMap ℝ ℂ)) := by
      constructor
      · rw [hHc, hHAc]; exact hcond.1
      · rw [hHc, hHAc]; exact hcond.2
    let Wc : Submodule ℂ ((Fin k → ℂ) × (Fin k → ℂ)) :=
      pairRowSpace (H.map (algebraMap ℝ ℂ)) (HA.map (algebraMap ℝ ℂ))
    have hleWc : pi2 (K := ℂ) Wc ≤ pi1 (K := ℂ) Wc := by
      rw [pi2_pairRowSpace, pi1_pairRowSpace]
      exact (compressedAlgebraic_iff_rowSpace
        (H.map (algebraMap ℝ ℂ)) (HA.map (algebraMap ℝ ℂ))).mp hcond'.1
    have hspecWc : ∀ z : ℂ,
        Module.finrank ℂ ↥(piLam (K := ℂ) z Wc) =
          Module.finrank ℂ ↥(pi1 (K := ℂ) Wc) := by
      intro z
      rw [piLam_pairRowSpace, pi1_pairRowSpace]
      have hz := hcond'.2 z
      rw [rank_eq_finrank_rowSpace
          (pencil (H.map (algebraMap ℝ ℂ)) (HA.map (algebraMap ℝ ℂ)) z)] at hz
      -- `compressedSpectral` gives equality of ranks; convert both to row-space dimensions.
      rw [rank_eq_finrank_rowSpace (H.map (algebraMap ℝ ℂ))] at hz
      exact hz
    have hmap : (pairComplex W).map (complexPairPi (ι := Fin k)).toLinearMap = Wc := by
      simpa [W, Wc] using map_pairComplex_eq_pairRowSpace H HA
    have hle_pair : pi2 (K := ℂ) (pairComplex W) ≤ pi1 (K := ℂ) (pairComplex W) := by
      apply (submodule_map_le_map_iff_of_injective
        (complexifyPi (ι := Fin k)).toLinearMap
        (complexifyPi (ι := Fin k)).injective).mp
      rw [← pi2_pairComplex_bridge H HA, ← pi1_pairComplex_bridge H HA]
      exact hleWc
    have hspec_pair : ∀ z : ℂ,
        Module.finrank ℂ ↥(piLam z (pairComplex W)) =
          Module.finrank ℂ ↥(pi1 (pairComplex W)) := by
      intro z
      have hz := hspecWc z
      rw [piLam_pairComplex_bridge H HA z, pi1_pairComplex_bridge H HA] at hz
      simpa [LinearEquiv.finrank_map_eq] using hz
    have hle_real : pi2 (K := ℝ) W ≤ pi1 (K := ℝ) W := by
      have hC : Q1.LinearAlgebra.Complexification.complexifySubmodule (pi2 (K := ℝ) W) ≤
          Q1.LinearAlgebra.Complexification.complexifySubmodule (pi1 (K := ℝ) W) := by
        simpa [pi1_pairComplex, pi2_pairComplex] using hle_pair
      intro x hx
      have hmem : ((x, (0 : Fin k → ℝ)) : (Fin k → ℝ) × (Fin k → ℝ)) ∈
          Q1.LinearAlgebra.Complexification.complexifySubmodule (pi2 (K := ℝ) W) :=
        ⟨hx, (pi2 (K := ℝ) W).zero_mem⟩
      exact (hC hmem).1
    have hsub : W0 ≤ W := by
      have hs := (sandwich (K := ℝ) D.L0 R N D.A).1
      simpa [W0, W, H, HA, L, compressedPairSpace] using hs
    have hbounds := spectral_extension_bounds (E := Fin k → ℝ) hW0' hsub hle_real hspec_pair
    have hfin : Module.finrank ℝ ↥W ≤ Module.finrank ℝ ↥W0 + r := by
      change Module.finrank ℝ ↥(compressedPairSpace (Matrix.fromRows D.L0 R) N D.A) ≤
        Module.finrank ℝ ↥(fixedRowPairSpace (K := ℝ) D.L0 N D.A) + r
      exact (sandwich (K := ℝ) D.L0 R N D.A).2.2
    have hlow : targetDimension (K := ℝ) W0 + 1 - fixedDimension (K := ℝ) W0 ≤
        Module.finrank ℝ ↥W - Module.finrank ℝ ↥W0 := by
      have hsle : Module.finrank ℝ ↥W0 ≤ Module.finrank ℝ ↥W := Submodule.finrank_mono hsub
      have h1 : targetDimension (K := ℝ) W0 ≤ Module.finrank ℝ ↥(pi1 (K := ℝ) W) := hbounds.1
      have h2 : Module.finrank ℝ ↥(pi1 (K := ℝ) W) <
          Module.finrank ℝ ↥W0 + (Module.finrank ℝ ↥W - Module.finrank ℝ ↥W0) := hbounds.2
      dsimp [targetDimension, fixedDimension]
      omega
    dsimp [targetDimension, fixedDimension] at hlow hfin ⊢
    omega
  by_cases hT : ∃ q, Feasible D q
  · let q0 := firstFeasible D hT
    have hqmin : qMin D = (q0 : WithTop ℕ) := qMin_eq_find D hT
    have hfeas : Feasible D q0 := feasible_firstFeasible D hT
    have hr0 : r0 ≤ q0 := hfeas.1
    obtain ⟨R, hVR⟩ := hfeas.2
    have hbound := hrow (q0 - r0) R hVR
    have hnat : r0 + (targetDimension (K := ℝ) W0 + 1 - fixedDimension (K := ℝ) W0) ≤ q0 := by
      omega
    rw [hqmin]
    exact WithTop.coe_le_coe.mpr (by simpa [W0] using hnat)
  · rw [(qMin_eq_top_iff D).mpr hT]
    simp

example : qMin_spectral_lower_bound_statement := @qMin_spectral_lower_bound

end Q1.Observer.MinimalOrder.Spectral
