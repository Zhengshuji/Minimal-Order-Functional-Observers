import Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.R02_01_02_SubspaceRepresentation.Statements
import Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.R02_01_02_SubspaceRepresentation.Internal.Auxiliary
import Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.R02_01_02_SubspaceRepresentation.Proofs.Projections
import Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.R02_01_02_SubspaceRepresentation.Internal.Consequences

/-! R02_01_02_SubspaceRepresentation 的正文证明（ProjectionsDerived）。 -/

namespace Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.SubspaceRepresentation

open Matrix Module LinearMap
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs
variable {K : Type*} [Field K]

/-- 02.01.02.8：含 `π_∞` 的等价形式。 -/
theorem projections_eq_U_iff {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k] [DecidableEq q]
    (C CA : Matrix p n K) (L : Matrix q n K) (N : Matrix n k K) (A : Matrix n n K)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker) :
    (rawAlgebraic C CA L (L * A) ∧ rawSpectral C CA L (L * A)) ↔
      ((∀ lam : K, piLam lam (compressedPairSpace L N A) = projectionU L N A) ∧
        piInf (compressedPairSpace L N A) = projectionU L N A) := by
  constructor
  · rintro ⟨hA, hB⟩
    have h := pi1_eq_pi2_eq_pilambda_eq_U' C CA L N A hN hA hB
    exact ⟨h.2, by simp [piInf, h.1]⟩
  · rintro ⟨hlam, _hinf⟩
    let W : Submodule K ((k → K) × (k → K)) := compressedPairSpace L N A
    have h0 : piLam (0 : K) W = pi1 W := by
      simpa [W, projectionU] using hlam 0
    have h12 : pi2 W ≤ pi1 W := by
      have h0' : pi2 W = pi1 W := by
        simpa [piLam, pi2,
          Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm.piLam_zero]
          using h0
      exact le_of_eq h0'
    have hA : rawAlgebraic C CA L (L * A) :=
      (condA_via_W C CA L (L * A) N hN).mpr h12
    have hB : rawSpectral C CA L (L * A) := by
      apply (condB_via_W C CA L (L * A) N hN).mpr
      intro lam
      have hfin : Module.finrank K ↥(piLam lam W) =
          Module.finrank K ↥(pi1 W) := by
        rw [show piLam lam W = pi1 W from by simpa [W, projectionU] using hlam lam]
      exact hfin
    exact ⟨hA, hB⟩

example : projections_eq_U_iff_statement := @projections_eq_U_iff

end Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.SubspaceRepresentation
