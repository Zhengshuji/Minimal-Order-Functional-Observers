import Architect
import Q1.Observer.Subspace.Statements
import Q1.Observer.Subspace.Proofs.Quotient
import Q1.LinearAlgebra.RowPair.Bridge
import Q1.LinearAlgebra.RowPair.Internal.Projections
import Q1.LinearAlgebra.RowPair.Structure
import Q1.LinearAlgebra.Compression.Proofs.Algebraic

/-!
# 02.03.02 结构约束与维数界：证明

证明只依赖子空间投影条件与通用维数界：
`π₁=π₂` 给 `dim W ≤ 2ω`；代数闭域上的特征值论证在 `ω>0` 时给 `ω+1≤dim W`。
-/

namespace Q1.Observer.Subspace

open Module Matrix
open Q1.LinearAlgebra.RowPair
open Q1.LinearAlgebra.RowCore
open Q1.LinearAlgebra.Compression

variable {K : Type*} [Field K]

/-- 由可行子空间的见证，把投影条件化为 `π₂(W)≤π₁(W)` 与所有频率投影等维。 -/
theorem feasible_projections {r0 n k : ℕ} (L0 : Matrix (Fin r0) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K)
    (W : Submodule K ((Fin k → K) × (Fin k → K)))
    (hW : FeasibleSubspace L0 N A W) :
    pi2 W ≤ pi1 W ∧
      ∀ lam : K, Module.finrank K ↥(piLam lam W) =
        Module.finrank K ↥(pi1 W) := by
  rcases hW with ⟨r, R, hWdef, hA, hS⟩
  let L : Matrix (Fin r0 ⊕ Fin r) (Fin n) K := Matrix.fromRows L0 R
  let H : Matrix (Fin r0 ⊕ Fin r) (Fin k) K := L * N
  let HA : Matrix (Fin r0 ⊕ Fin r) (Fin k) K := L * A * N
  have hW' : W = pairRowSpace H HA := by
    simpa [L, H, HA, compressedPairSpace] using hWdef.symm
  have hA' : compressedAlgebraic H HA := by simpa [L, H, HA] using hA
  have hS' : compressedSpectral H HA := by simpa [L, H, HA] using hS
  have hrow : rowSpace HA ≤ rowSpace H :=
    (compressedAlgebraic_iff_rowSpace H HA).mp hA'
  constructor
  · rw [hW', pi2_pairRowSpace, pi1_pairRowSpace]
    exact hrow
  · intro lam
    rw [hW', piLam_pairRowSpace, pi1_pairRowSpace]
    have hlam := hS' lam
    rw [rank_eq_finrank_rowSpace (pencil H HA lam),
      rank_eq_finrank_rowSpace H] at hlam
    exact hlam

/-- 可行子空间总在目标行对空间中。 -/
theorem feasible_le_target {r0 n k : ℕ} (L0 : Matrix (Fin r0) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K)
    (W : Submodule K ((Fin k → K) × (Fin k → K)))
    (hW : FeasibleSubspace L0 N A W) : W ≤ targetPairSpace N A := by
  rcases hW with ⟨r, R, hWdef, hA, hS⟩
  rw [← hWdef]
  let M := pairMatrix N A
  let e := Q1.LinearAlgebra.RowPair.Bridge.splitEquiv (K := K) (k := k)
  have h := Submodule.map_mono (f := e.toLinearMap)
    (Q1.LinearAlgebra.RowCore.rowSpace_mul_le (Matrix.fromRows L0 R) M)
  have h1 : (rowSpace (Matrix.fromRows L0 R * M)).map e.toLinearMap =
      compressedPairSpace (Matrix.fromRows L0 R) N A := by
    simpa [M, e, compressedPairSpace] using
      (Q1.LinearAlgebra.RowPair.Bridge.rowSpace_mul_pairMatrix_map'
        (K := K) (L := Matrix.fromRows L0 R) (N := N) (A := A))
  have h2 : (rowSpace M).map e.toLinearMap = targetPairSpace N A := by
    simpa [M, e, targetPairSpace, pairSpace] using
      (Q1.LinearAlgebra.RowPair.Bridge.rowSpace_pairMatrix_map
        (K := K) (n := n) (k := k) N A)
  rw [h1, h2] at h
  exact h

/-- 02.03.02 §3.1：可行子空间的维数上下界。 -/
@[blueprint "subspace.bounds"
  (title := /-- 02.03.02 §3.1 结构上下界 -/)
  (statement := /-- 设 $W$ 可行且 $\omega=\dim\pi_1(W)>0$，则 $\omega+1\le\dim W\le2\omega$。 -/)
  (proof := /-- π₂≤π₁ 与谱条件给出 π₁=π₂，于是 dim W≤2ω；代数闭域上的特征值论证给下界 ω+1≤dim W。 -/)
  (hasProof := true) (latexEnv := "claim")]
theorem finrank_bounds [IsAlgClosed K] {r0 n k : ℕ}
    (L0 : Matrix (Fin r0) (Fin n) K) (N : Matrix (Fin n) (Fin k) K)
    (A : Matrix (Fin n) (Fin n) K)
    (W : Submodule K ((Fin k → K) × (Fin k → K)))
    (hW : FeasibleSubspace L0 N A W)
    (hω : 0 < Module.finrank K ↥(pi1 W)) :
    Module.finrank K ↥(pi1 W) + 1 ≤ Module.finrank K ↥W ∧
      Module.finrank K ↥W ≤ 2 * Module.finrank K ↥(pi1 W) := by
  have hp := feasible_projections L0 N A W hW
  refine ⟨?_, ?_⟩
  · exact Q1.LinearAlgebra.RowPair.Structure.finrank_add_one_le_of_spectral hp.1 hω hp.2
  · have h12 : pi1 W = pi2 W := by
      apply pi1_eq_pi2_of_spectral hp.1
      simpa [piLam_zero] using hp.2 0
    exact Q1.LinearAlgebra.RowPair.Structure.finrank_le_two_mul_of_pi1_eq_pi2 W h12

example : finrank_bounds_statement := @finrank_bounds

/-- 02.03.02 §3.2：`π₁(W)=π₂(W)` 且两者含于 `S=row(A N)`。 -/
@[blueprint "subspace.U_subset_S"
  (title := /-- 02.03.02 §3.2 第一投影含于目标空间 -/)
  (statement := /-- 若 $W$ 可行，则 $\pi_1(W)=\pi_2(W)$，且二者都包含于 $S=\operatorname{row}(AN)$。 -/)
  (proof := /-- 投影条件与零频率秩相等给 $\pi_1=\pi_2$；由 $W\subseteq T_{\mathrm{pair}}$ 取第二投影并识别为 $\operatorname{row}(AN)$。 -/)
  (hasProof := true) (latexEnv := "claim")]
theorem U_subset_S {r0 n k : ℕ} (L0 : Matrix (Fin r0) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K)
    (W : Submodule K ((Fin k → K) × (Fin k → K)))
    (hW : FeasibleSubspace L0 N A W) :
    pi1 W = pi2 W ∧ pi1 W ≤ rowSpace (A * N) ∧ pi2 W ≤ rowSpace (A * N) := by
  have hp := feasible_projections L0 N A W hW
  have h12 : pi1 W = pi2 W := by
    apply pi1_eq_pi2_of_spectral hp.1
    simpa [piLam_zero] using hp.2 0
  have hle := feasible_le_target L0 N A W hW
  have h := Submodule.map_mono (f := LinearMap.snd K (Fin k → K) (Fin k → K)) hle
  change pi2 W ≤ pi2 (targetPairSpace N A) at h
  rw [show targetPairSpace N A = pairRowSpace N (A * N) from rfl, pi2_pairRowSpace] at h
  exact ⟨h12, by rw [h12]; exact h, h⟩

example : U_subset_S_statement := @U_subset_S

/-- 02.03.02 §3.3：可行子空间落在 `T_pair ∩ (S×S)` 中。 -/
@[blueprint "subspace.inter"
  (title := /-- 02.03.02 §3.3 子空间落在交中 -/)
  (statement := /-- 若 $W$ 可行，则 $W\subseteq\mathcal T_{\mathrm{pair}}\cap(S\times S)$。 -/)
  (proof := /-- 由可行性得 $W\subseteq T_{\mathrm{pair}}$；又 $W$ 嵌入 $\pi_1(W)\times\pi_2(W)$，配合 §3.2 的 $\pi_1,\pi_2\subseteq S$ 得 $W\subseteq S\times S$。 -/)
  (hasProof := true) (latexEnv := "corollary")]
theorem W_subset_inter {r0 n k : ℕ} (L0 : Matrix (Fin r0) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K)
    (W : Submodule K ((Fin k → K) × (Fin k → K)))
    (hW : FeasibleSubspace L0 N A W) :
    W ≤ targetPairSpace N A ⊓
      (rowSpace (A * N)).prod (rowSpace (A * N)) := by
  refine le_inf (feasible_le_target L0 N A W hW) ?_
  have hU := U_subset_S L0 N A W hW
  have hprod : W ≤ (pi1 W).prod (pi2 W) := by
    rintro ⟨x, y⟩ hxy
    exact ⟨(Submodule.mem_map).mpr ⟨(x, y), hxy, rfl⟩,
      (Submodule.mem_map).mpr ⟨(x, y), hxy, rfl⟩⟩
  exact hprod.trans (Submodule.prod_mono hU.2.1 hU.2.2)

example : W_subset_inter_statement := @W_subset_inter

end Q1.Observer.Subspace
