import Architect
import Q1.LinearAlgebra.RowPair.Proofs.Projections

/-! 02.01.02 §3.8 含 π_∞ 的等价形式。 -/

namespace Q1.LinearAlgebra.RowPair

open Matrix Module LinearMap
open Q1.LinearAlgebra.Compression
open Q1.LinearAlgebra.RowCore

/-- 02.01.02.8：`(5a) ∧ (5b)` 等价于所有有限频率投影和 `π_∞` 都等于 `U`。 -/
@[blueprint "projection.infinity"
  (title := /-- 02.01.02 §3.8 含无穷远投影的等价形式 -/)
  (statement := /-- 对 $K=[L_0;R]$、$W=\operatorname{row}(\rho(K))$，$(5a)\land(5b)$ 等价于所有有限频率像与 $\pi_\infty$ 都等于 $U$。 -/)
  (proof := /-- 正向由关键等式与 $\pi_\infty=\pi_1$；反向由 $\pi_\infty(W)=U$ 与 $0$ 频率投影 $\pi_0=\pi_2$ 推出 $\pi_1=\pi_2$，再用关键等式。 -/)
  (hasProof := true) (latexEnv := "corollary")]
theorem projections_eq_U_iff {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k]
    (C CA : Matrix p n ℂ) (L : Matrix q n ℂ) (N : Matrix n k ℂ)
    (A : Matrix n n ℂ)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker) :
    (rawAlgebraic C CA L (L * A) ∧ rawSpectral C CA L (L * A)) ↔
      ((∀ lam : ℂ, piLam lam (compressedPairSpace L N A) = projectionU L N A) ∧
        piInf (compressedPairSpace L N A) = projectionU L N A) := by
  classical
  let W : Submodule ℂ ((k → ℂ) × (k → ℂ)) := compressedPairSpace L N A
  have hkey := pi1_eq_pi2_eq_piLam_iff C CA L (L * A) N hN
  constructor
  · rintro ⟨hA, hB⟩
    obtain ⟨h12, hlam⟩ := hkey.mp ⟨hA, hB⟩
    refine ⟨?_, ?_⟩
    · intro lam
      have := hlam lam
      simpa [W, compressedPairSpace, pairRowSpace, projectionU, piLam, pi1] using this
    · simp [piInf, projectionU]
  · rintro ⟨hlam, _hinf⟩
    apply hkey.mpr
    constructor
    · have h0 : piLam (0 : ℂ) W = pi1 W := by
        have := hlam 0
        simpa [W, compressedPairSpace, pairRowSpace, projectionU, piLam, pi1] using this
      rw [piLam_zero] at h0
      exact h0.symm
    · intro lam
      have := hlam lam
      simpa [W, compressedPairSpace, pairRowSpace, projectionU, piLam, pi1] using this

example : projections_eq_U_iff_statement := @projections_eq_U_iff

end Q1.LinearAlgebra.RowPair
