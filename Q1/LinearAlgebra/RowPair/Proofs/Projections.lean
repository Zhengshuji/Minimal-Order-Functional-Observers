import Architect
import Q1.LinearAlgebra.RowPair.Statements
import Q1.LinearAlgebra.Compression.Proofs.Algebraic
import Q1.LinearAlgebra.Compression.Proofs.Spectral
import Q1.LinearAlgebra.RowPair.Internal.Projections

/-! 02.01.02 §3.5–3.7 投影条件。 -/

namespace Q1.LinearAlgebra.RowPair

open Matrix Module LinearMap
open Q1.LinearAlgebra.Compression
open Q1.LinearAlgebra.RowCore

/-- 02.01.02.5：`(5a)` 的投影形式。 -/
@[blueprint "projection.condA"
  (title := /-- 02.01.02 §3.5 代数条件的投影形式 -/)
  (statement := /-- 对 $W=\operatorname{row}[H,H_A]$，$(5a)$ 等价于 $\pi_2(W)\subseteq\pi_1(W)$。 -/)
  (proof := /-- $\pi_1(W)=\operatorname{row}H$、$\pi_2(W)=\operatorname{row}H_A$，再代入压缩判据的行空间形式。 -/)
  (hasProof := true) (latexEnv := "claim")]
theorem condA_via_W {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k]
    (C CA : Matrix p n ℂ) (L LA : Matrix q n ℂ) (N : Matrix n k ℂ)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker) :
    rawAlgebraic C CA L LA ↔
      pi2 (pairRowSpace (L * N) (LA * N)) ≤
        pi1 (pairRowSpace (L * N) (LA * N)) := by
  rw [rawAlgebraic_iff_rowSpace C CA L LA N hN]
  rw [pi2_pairRowSpace, pi1_pairRowSpace]

example : condA_via_W_statement := @condA_via_W

/-- 02.01.02.6：`(5b)` 的投影形式。 -/
@[blueprint "projection.condB"
  (title := /-- 02.01.02 §3.6 谱条件的投影形式 -/)
  (statement := /-- 对 $W=\operatorname{row}[H,H_A]$，$(5b)$ 等价于对每个 $\lambda\in\mathbb C$，$\dim\pi_\lambda(W)=\dim\pi_1(W)$。 -/)
  (proof := /-- $\pi_\lambda(W)=\operatorname{row}(\lambda H-H_A)$，再代入谱条件的逐点秩形式与行空间维数。 -/)
  (hasProof := true) (latexEnv := "claim")]
theorem condB_via_W {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k]
    (C CA : Matrix p n ℂ) (L LA : Matrix q n ℂ) (N : Matrix n k ℂ)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker) :
    rawSpectral C CA L LA ↔
      ∀ lam : ℂ, Module.finrank ℂ ↥(piLam lam (pairRowSpace (L * N) (LA * N)))
        = Module.finrank ℂ ↥(pi1 (pairRowSpace (L * N) (LA * N))) := by
  rw [rawSpectral_iff_pointwiseRank C CA L LA N hN]
  constructor
  · intro h lam
    rw [piLam_pairRowSpace, pi1_pairRowSpace,
      ← rank_eq_finrank_rowSpace (lam • (L * N) - (LA * N)),
      ← rank_eq_finrank_rowSpace (L * N)]
    exact h lam
  · intro h lam
    have hlam := h lam
    rw [piLam_pairRowSpace, pi1_pairRowSpace,
      ← rank_eq_finrank_rowSpace (lam • (L * N) - (LA * N)),
      ← rank_eq_finrank_rowSpace (L * N)] at hlam
    exact hlam

example : condB_via_W_statement := @condB_via_W

/-- 02.01.02.7：代数条件与谱条件同时成立当且仅当三个投影都等于 `U`。 -/
@[blueprint "projection.key"
  (title := /-- 02.01.02 §3.7 关键等式 -/)
  (statement := /-- 对 $W=\operatorname{row}[H,H_A]$，$(5a)\land(5b)$ 等价于 $\pi_1(W)=\pi_2(W)$ 且对所有 $\lambda$ 有 $\pi_\lambda(W)=\pi_1(W)$。 -/)
  (proof := /-- 取 $\lambda=0$ 由等维得到 $\pi_2=\pi_1$；再由因子化 $H_A=FH$ 得到频像包含关系并合并等维。反向直接由两个投影条件和投影定义读取。 -/)
  (hasProof := true) (latexEnv := "proposition")]
theorem pi1_eq_pi2_eq_piLam_iff {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k]
    (C CA : Matrix p n ℂ) (L LA : Matrix q n ℂ) (N : Matrix n k ℂ)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker) :
    (rawAlgebraic C CA L LA ∧ rawSpectral C CA L LA) ↔
      (pi1 (pairRowSpace (L * N) (LA * N)) = pi2 (pairRowSpace (L * N) (LA * N)) ∧
        ∀ lam : ℂ, piLam lam (pairRowSpace (L * N) (LA * N))
          = pi1 (pairRowSpace (L * N) (LA * N))) := by
  classical
  let H : Matrix q k ℂ := L * N
  let HA : Matrix q k ℂ := LA * N
  let W : Submodule ℂ ((k → ℂ) × (k → ℂ)) := pairRowSpace H HA
  constructor
  · rintro ⟨hA, hB⟩
    have hcondA : pi2 W ≤ pi1 W := (condA_via_W C CA L LA N hN).mp hA
    have hcondB : ∀ lam : ℂ,
        Module.finrank ℂ ↥(piLam lam W) = Module.finrank ℂ ↥(pi1 W) :=
      (condB_via_W C CA L LA N hN).mp hB
    have h0 : Module.finrank ℂ ↥(piLam (0 : ℂ) W) =
        Module.finrank ℂ ↥(pi1 W) := hcondB 0
    have h12 : pi1 W = pi2 W := pi1_eq_pi2_of_spectral hcondA h0
    obtain ⟨F, hF⟩ :=
      (rawAlgebraic_iff_exists_factor C CA L LA N hN).mp hA
    have hlam_le (lam : ℂ) : piLam lam W ≤ pi1 W := by
      have hpiLam : piLam lam W = rowSpace (lam • H - HA) := by
        simpa [W, H, HA] using piLam_pairRowSpace H HA lam
      have hpi1 : pi1 W = rowSpace H := by
        simpa [W, H, HA] using pi1_pairRowSpace H HA
      rw [hpiLam, hpi1]
      have hpencil : lam • H - HA = (lam • (1 : Matrix q q ℂ) - F) * H := by
        simpa [H, HA, pencil] using pencil_eq_of_factor L N LA F hF lam
      rw [hpencil]
      exact Q1.LinearAlgebra.Compression.rowSpace_mul_le
        (lam • (1 : Matrix q q ℂ) - F) H
    refine ⟨h12, fun lam => ?_⟩
    exact Submodule.eq_of_le_of_finrank_eq (hlam_le lam) (hcondB lam)
  · rintro ⟨h12, hlam⟩
    have hle : pi2 W ≤ pi1 W := le_of_eq h12.symm
    refine ⟨(condA_via_W C CA L LA N hN).mpr (by simpa [W, H, HA] using hle), ?_⟩
    apply (condB_via_W C CA L LA N hN).mpr
    intro lam
    have hsub : piLam lam W = pi1 W := by
      simpa [W, H, HA] using hlam lam
    rw [hsub]

example : pi1_eq_pi2_eq_piLam_iff_statement := @pi1_eq_pi2_eq_piLam_iff

end Q1.LinearAlgebra.RowPair
