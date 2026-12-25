import Architect
import Q1.Observer.Subspace.Statements
import Q1.LinearAlgebra.RowSpace.Sandwich
import Q1.LinearAlgebra.RowPair.Bridge

/-!
# 02.03.01 商空间与自由行实现：证明

02.03.01 的夹逼/可实现性先在 `pairMatrix N A` 的普通行空间中证明，再经
`RowPair.Bridge.splitEquiv` 传回行对乘积空间；不再为行对空间重复通用 Sandwich。
-/

namespace Q1.Observer.Subspace

open Module Matrix
open Q1.LinearAlgebra.RowPair
open Q1.LinearAlgebra.RowPair.Bridge
open Q1.LinearAlgebra.RowCore
open Q1.LinearAlgebra.Compression
open Q1.LinearAlgebra.RowSpace.Sandwich

variable {K : Type*} [Field K]

/-- 02.03.01 §3.2：夹逼。 -/
@[blueprint "subspace.sandwich"
  (title := /-- 02.03.01 §3.2 夹逼 -/)
  (statement := /-- 对任意 $L=[L_0;R]$，有 $W_0\subseteq \rho(\operatorname{row}L)\subseteq \mathcal T_{\mathrm{pair}}$，且 $\dim\rho(\operatorname{row}L)\le\dim W_0+r$。 -/)
  (proof := /-- 把行对空间经 splitEquiv 写成 [N,AN] 的普通行空间，套用通用 Sandwich 夹逼定理。 -/)
  (hasProof := true) (latexEnv := "claim")]
theorem sandwich {r0 r n k : ℕ} (L0 : Matrix (Fin r0) (Fin n) K)
    (R : Matrix (Fin r) (Fin n) K) (N : Matrix (Fin n) (Fin k) K)
    (A : Matrix (Fin n) (Fin n) K) :
    fixedRowPairSpace L0 N A ≤ compressedPairSpace (Matrix.fromRows L0 R) N A ∧
    compressedPairSpace (Matrix.fromRows L0 R) N A ≤ targetPairSpace N A ∧
    Module.finrank K ↥(compressedPairSpace (Matrix.fromRows L0 R) N A) ≤
      Module.finrank K ↥(fixedRowPairSpace L0 N A) + r := by
  let M := pairMatrix N A
  let e := splitEquiv (K := K) (k := k)
  have hs := Q1.LinearAlgebra.RowSpace.Sandwich.sandwich L0 R M
  have hfix : (rowSpace (L0 * M)).map e.toLinearMap = fixedRowPairSpace L0 N A := by
    simpa [M, e, fixedRowPairSpace] using
      (rowSpace_mul_pairMatrix_map' (K := K) (L := L0) (N := N) (A := A))
  have hcomp : (rowSpace (Matrix.fromRows L0 R * M)).map e.toLinearMap =
      compressedPairSpace (Matrix.fromRows L0 R) N A := by
    simpa [M, e, compressedPairSpace] using
      (rowSpace_mul_pairMatrix_map' (K := K) (L := Matrix.fromRows L0 R) (N := N) (A := A))
  have htarget : (rowSpace M).map e.toLinearMap = targetPairSpace N A := by
    simpa [M, e, targetPairSpace, pairSpace] using
      (rowSpace_pairMatrix_map (K := K) (n := n) (k := k) N A)
  refine ⟨?_, ?_, ?_⟩
  · rw [← hfix, ← hcomp]
    exact Submodule.map_mono (f := e.toLinearMap) hs.1
  · rw [← hcomp, ← htarget]
    exact Submodule.map_mono (f := e.toLinearMap) hs.2.1
  · have hdim : Module.finrank K ↥(rowSpace (Matrix.fromRows L0 R * M)) ≤
        Module.finrank K ↥(rowSpace (L0 * M)) + r := by
      simpa using hs.2.2.1
    have hf1 : Module.finrank K ↥(compressedPairSpace (Matrix.fromRows L0 R) N A)
        = Module.finrank K ↥(rowSpace (Matrix.fromRows L0 R * M)) := by
      rw [← hcomp]
      exact LinearEquiv.finrank_map_eq e _
    have hf0 : Module.finrank K ↥(fixedRowPairSpace L0 N A)
        = Module.finrank K ↥(rowSpace (L0 * M)) := by
      rw [← hfix]
      exact LinearEquiv.finrank_map_eq e _
    rw [hf1, hf0]
    exact hdim

example : sandwich_statement := @sandwich

/-- 02.03.01 §3.6：可实现性的充要条件。 -/
@[blueprint "subspace.sandwichConverse"
  (title := /-- 02.03.01 §3.6 可实现性的充要条件 -/)
  (statement := /-- 子空间 $W$ 可由 $r$ 行自由块实现，当且仅当 $W_0\subseteq W\subseteq\mathcal T_{\mathrm{pair}}$ 且 $\dim W\le\dim W_0+r$。 -/)
  (proof := /-- 经 splitEquiv 回到普通行空间：若 $W_0\subseteq W\subseteq\operatorname{row}M$ 且维数不超过 $\dim W_0+r$，通用 sandwich_converse 给出列坐标块 $R$；再映射回去即得自由行实现。 -/)
  (hasProof := true) (latexEnv := "claim")]
theorem sandwich_converse {r0 r n k : ℕ} (L0 : Matrix (Fin r0) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K)
    (W : Submodule K ((Fin k → K) × (Fin k → K)))
    (hW0 : fixedRowPairSpace L0 N A ≤ W)
    (hWT : W ≤ targetPairSpace N A)
    (hdim : Module.finrank K ↥W ≤
      Module.finrank K ↥(fixedRowPairSpace L0 N A) + r) :
    ∃ R : Matrix (Fin r) (Fin n) K,
      compressedPairSpace (Matrix.fromRows L0 R) N A = W := by
  let M := pairMatrix N A
  let e := splitEquiv (K := K) (k := k)
  have hfix : (rowSpace (L0 * M)).map e.toLinearMap = fixedRowPairSpace L0 N A := by
    simpa [M, e, fixedRowPairSpace] using
      (rowSpace_mul_pairMatrix_map' (K := K) (L := L0) (N := N) (A := A))
  have htarget : (rowSpace M).map e.toLinearMap = targetPairSpace N A := by
    simpa [M, e, targetPairSpace, pairSpace] using
      (rowSpace_pairMatrix_map (K := K) (n := n) (k := k) N A)
  let W' : Submodule K ((Fin k ⊕ Fin k) → K) := W.map e.symm.toLinearMap
  have hW'e : W'.map e.toLinearMap = W := by
    simpa [W', e] using map_splitEquiv_map_splitEquiv_symm (K := K) W
  have hW0' : rowSpace (L0 * M) ≤ W' := by
    have h := Submodule.map_mono (f := e.symm.toLinearMap) hW0
    rw [← hfix, map_splitEquiv_symm_map_splitEquiv (K := K) (rowSpace (L0 * M))] at h
    exact h
  have hWT' : W' ≤ rowSpace M := by
    have h := Submodule.map_mono (f := e.symm.toLinearMap) hWT
    rw [← htarget, map_splitEquiv_symm_map_splitEquiv (K := K) (rowSpace M)] at h
    exact h
  have hdim' : Module.finrank K ↥W' ≤
      Module.finrank K ↥(rowSpace (L0 * M)) + r := by
    have hfe : Module.finrank K ↥W' = Module.finrank K ↥W := by
      rw [← hW'e]
      exact (LinearEquiv.finrank_map_eq e W').symm
    have hf0 : Module.finrank K ↥(rowSpace (L0 * M)) =
        Module.finrank K ↥(fixedRowPairSpace L0 N A) := by
      rw [← hfix]
      exact (LinearEquiv.finrank_map_eq e (rowSpace (L0 * M))).symm
    omega
  obtain ⟨R, hR⟩ :=
    Q1.LinearAlgebra.RowSpace.Sandwich.sandwich_converse (K := K) L0 M W' hW0' hWT' hdim'
  refine ⟨R, ?_⟩
  have h := congrArg (fun S : Submodule K ((Fin k ⊕ Fin k) → K) => S.map e.toLinearMap) hR
  rw [rowSpace_mul_pairMatrix_map' (K := K) (L := Matrix.fromRows L0 R) (N := N) (A := A),
    hW'e] at h
  simpa [compressedPairSpace] using h

example : sandwich_converse_statement := @sandwich_converse

end Q1.Observer.Subspace
