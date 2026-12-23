import Q1.LinearAlgebra.RowPair.Statements
import Q1.LinearAlgebra.Compression.Proofs.Algebraic
import Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm.Main

/-!
# 02.01.02 §3.5–3.7 投影条件

直接使用 `W = row [H, H_A]` 上的投影定义与压缩判据的已证明结果。
-/

namespace Q1.LinearAlgebra.RowPair

open Matrix Module LinearMap
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion

/-- 02.01.02.5：`(5a)` 的投影形式。 -/
theorem condA_via_W {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k]
    (C CA : Matrix p n ℂ) (L LA : Matrix q n ℂ) (N : Matrix n k ℂ)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker) :
    rawAlgebraic C CA L LA ↔
      pi2 (pairRowSpace (L * N) (LA * N)) ≤
        pi1 (pairRowSpace (L * N) (LA * N)) := by
  simpa only [pairRowSpace, pi1, pi2] using
    (Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm.raw_conditions_via_W
      C CA L LA N hN).1

example : condA_via_W_statement := @condA_via_W

/-- 02.01.02.6：`(5b)` 的投影形式。 -/
theorem condB_via_W {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k]
    (C CA : Matrix p n ℂ) (L LA : Matrix q n ℂ) (N : Matrix n k ℂ)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker) :
    rawSpectral C CA L LA ↔
      ∀ lam : ℂ, Module.finrank ℂ ↥(piLam lam (pairRowSpace (L * N) (LA * N)))
        = Module.finrank ℂ ↥(pi1 (pairRowSpace (L * N) (LA * N))) := by
  simpa only [pairRowSpace, pi1, piLam] using
    (Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm.raw_conditions_via_W
      C CA L LA N hN).2

example : condB_via_W_statement := @condB_via_W

/-- 02.01.02.7：代数条件与谱条件同时成立当且仅当三个投影都等于 `U`。 -/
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
    have h0 : Module.finrank ℂ ↥(Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm.piLam 0 W)
        = Module.finrank ℂ ↥(Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm.pi1 W) := by
      simpa only [pi1, piLam] using hcondB 0
    have h12 : pi1 W = pi2 W := by
      simpa only [pi1, pi2] using
        (Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm.pi1_eq_pi2_of_spectral
          (by simpa only [pi1, pi2] using hcondA) h0)
    obtain ⟨F, hF⟩ :=
      (Q1.LinearAlgebra.Compression.rawAlgebraic_iff_exists_factor C CA L LA N hN).mp hA
    have hlam_le (lam : ℂ) : piLam lam W ≤ pi1 W := by
      have hpiLam : piLam lam W = rowSpace (lam • H - HA) := by
        simpa [W, H, HA, piLam, pairRowSpace] using
          Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm.piLam_pairRowSpace H HA lam
      have hpi1 : pi1 W = rowSpace H := by
        simpa [W, H, HA, pi1, pairRowSpace] using
          Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm.pi1_pairRowSpace H HA
      rw [hpiLam, hpi1]
      have hpencil : lam • H - HA = (lam • (1 : Matrix q q ℂ) - F) * H := by
        simpa [H, HA, Q1.LinearAlgebra.Compression.pencil] using
          Q1.LinearAlgebra.Compression.pencil_eq_of_factor L N LA F hF lam
      rw [hpencil]
      exact Q1.LinearAlgebra.Compression.rowSpace_mul_le (lam • (1 : Matrix q q ℂ) - F) H
    refine ⟨h12, fun lam => ?_⟩
    exact Submodule.eq_of_le_of_finrank_eq (hlam_le lam) (hcondB lam)
  · rintro ⟨h12, hlam⟩
    have hle : pi2 W ≤ pi1 W := le_of_eq h12.symm
    refine ⟨(condA_via_W C CA L LA N hN).mpr (by simpa [W, H, HA] using hle), ?_⟩
    apply (condB_via_W C CA L LA N hN).mpr
    intro lam
    have hsub : piLam lam (pairRowSpace (L * N) (LA * N)) =
        pi1 (pairRowSpace (L * N) (LA * N)) := by
      simpa [W, H, HA] using hlam lam
    rw [hsub]

example : pi1_eq_pi2_eq_piLam_iff_statement := @pi1_eq_pi2_eq_piLam_iff

end Q1.LinearAlgebra.RowPair
