import Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.R02_01_02_SubspaceRepresentation.Statements
import Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.R02_01_02_SubspaceRepresentation.Internal.Auxiliary

/-! R02_01_02_SubspaceRepresentation 的正文证明（Projections）。 -/

namespace Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.SubspaceRepresentation

open Matrix Module LinearMap
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs
variable {K : Type*} [Field K]

/-- 02.01.02.5：`(5a)` 的投影形式。 -/
theorem condA_via_W {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k]
    (C CA : Matrix p n K) (L LA : Matrix q n K) (N : Matrix n k K)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker) :
    rawAlgebraic C CA L LA ↔
      pi2 (pairRowSpace (L * N) (LA * N)) ≤
        pi1 (pairRowSpace (L * N) (LA * N)) :=
  (Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm.raw_conditions_via_W
    C CA L LA N hN).1

example : condA_via_W_statement := @condA_via_W

/-- 02.01.02.6：`(5b)` 的投影形式。 -/
theorem condB_via_W {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k]
    (C CA : Matrix p n K) (L LA : Matrix q n K) (N : Matrix n k K)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker) :
    rawSpectral C CA L LA ↔
      ∀ lam : K, Module.finrank K ↥(piLam lam (pairRowSpace (L * N) (LA * N)))
        = Module.finrank K ↥(pi1 (pairRowSpace (L * N) (LA * N))) :=
  (Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm.raw_conditions_via_W
    C CA L LA N hN).2

example : condB_via_W_statement := @condB_via_W

/-- 02.01.02.7：`(5a)∧(5b)` 等价于四个投影都等于 `U`。 -/
theorem pi1_eq_pi2_eq_pilambda_eq_U {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k] [DecidableEq q]
    (C CA : Matrix p n K) (L LA : Matrix q n K) (N : Matrix n k K)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker)
    (hA : rawAlgebraic C CA L LA) (hB : rawSpectral C CA L LA) :
    pi1 (pairRowSpace (L * N) (LA * N)) =
        pi2 (pairRowSpace (L * N) (LA * N)) ∧
      ∀ lam : K,
        piLam lam (pairRowSpace (L * N) (LA * N)) =
          pi1 (pairRowSpace (L * N) (LA * N)) := by
  classical
  let H : Matrix q k K := L * N
  let HA : Matrix q k K := LA * N
  let W : Submodule K ((k → K) × (k → K)) := pairRowSpace H HA
  have hcondA : pi2 W ≤ pi1 W :=
    (condA_via_W C CA L LA N hN).mp hA
  have hcondB : ∀ lam : K,
      Module.finrank K ↥(piLam lam W) = Module.finrank K ↥(pi1 W) :=
    (condB_via_W C CA L LA N hN).mp hB
  have h12 : pi1 W = pi2 W := by
    apply Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm.pi1_eq_pi2_of_spectral
      hcondA
    simpa [W, piLam, Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm.piLam_zero]
      using hcondB 0
  have hrow : rowSpace HA ≤ rowSpace H :=
    (Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion.compressedAlgebraic_iff_rowSpace
      H HA).mp
      ((Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion.rawAlgebraic_iff_compressed
        C CA L LA N hN).mp hA)
  obtain ⟨F, hF⟩ :=
    Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion.exists_factor_of_rowSpace_le
      H HA hrow
  have hlam (lam : K) : piLam lam W ≤ pi1 W := by
    have hpiLam : piLam lam W = rowSpace (lam • H - HA) := by
      simpa [W, piLam] using
        Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm.piLam_pairRowSpace H HA lam
    have hpi1 : pi1 W = rowSpace H := by
      simpa [W, pi1] using
        Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm.pi1_pairRowSpace H HA
    rw [hpiLam, hpi1]
    have hpencil : lam • H - HA = (lam • (1 : Matrix q q K) - F) * H := by
      rw [hF]
      exact Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion.claim3_pencil_eq
        F H lam
    rw [hpencil]
    exact Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion.rowSpace_mul_le
      (lam • (1 : Matrix q q K) - F) H
  refine ⟨h12, fun lam => ?_⟩
  exact Submodule.eq_of_le_of_finrank_eq (hlam lam) (hcondB lam)

example : pi1_eq_pi2_eq_pilambda_eq_U_statement := @pi1_eq_pi2_eq_pilambda_eq_U

end Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.SubspaceRepresentation
