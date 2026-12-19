import Q1.Section00_EquivalentReformulation.Subsection03_Projections.R00_03_01_RowSpaceForm.Main
import Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.R00_02_01_AttainablePairs.Main
import Q1.Section00_EquivalentReformulation.Subsection01_Compression.R00_01_02_CompressionCriterion.Main
import Q1.Section02_EquivalentReformulation.Tools.PairBridge
import Q1.Tools.RowSpace

/-! 02.01.02：子空间表示与投影条件的 Section 02 接口。 -/

namespace Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.SubspaceRepresentation

open Matrix Module LinearMap
open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion
open Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.AttainablePairs

variable {K : Type*} [Field K]

/-- 02.01.02.1：行对映射 `ρ(u)=uM_pair`。 -/
def pairRowMap {n k : Type*} [Fintype n] [Fintype k]
    (N : Matrix n k K) (A : Matrix n n K) :
    ((n → K) →ₗ[K] (k ⊕ k → K)) :=
  rowMul (rowPairMatrix N A)

/-- 02.01.02.2：矩阵行对空间 `T_pair = row M_pair`。 -/
abbrev pairMatrixSpace {n k : Type*} [Fintype n] [Fintype k]
    (N : Matrix n k K) (A : Matrix n n K) : Submodule K (k ⊕ k → K) :=
  rowSpace (rowPairMatrix N A)

/-- 02.01.02.2：压缩行对空间 `W`（乘积坐标形式）。 -/
abbrev compressedPairSpace {q n k : Type*} [Fintype q] [Fintype n] [Fintype k]
    (L : Matrix q n K) (N : Matrix n k K) (A : Matrix n n K) :
    Submodule K ((k → K) × (k → K)) :=
  Q1.Section00_EquivalentReformulation.Subsection03_Projections.RowSpaceForm.pairRowSpace
    (L * N) ((L * A) * N)

/-- 02.01.02.3：第一投影 `π_1`。 -/
abbrev pi1 {F G : Type*} [AddCommGroup F] [Module K F] [AddCommGroup G] [Module K G]
    (W : Submodule K (F × G)) : Submodule K F :=
  Q1.Section00_EquivalentReformulation.Subsection03_Projections.RowSpaceForm.pi1 W

/-- 02.01.02.3：第二投影 `π_2`。 -/
abbrev pi2 {F G : Type*} [AddCommGroup F] [Module K F] [AddCommGroup G] [Module K G]
    (W : Submodule K (F × G)) : Submodule K G :=
  Q1.Section00_EquivalentReformulation.Subsection03_Projections.RowSpaceForm.pi2 W

/-- 02.01.02.3：方向 `λ` 的投影 `π_λ`。 -/
abbrev piLam {F : Type*} [AddCommGroup F] [Module K F]
    (lam : K) (W : Submodule K (F × F)) : Submodule K F :=
  Q1.Section00_EquivalentReformulation.Subsection03_Projections.RowSpaceForm.piLam lam W

/-- 02.01.02.3：`π_∞ := π_1`。 -/
abbrev piInf {F G : Type*} [AddCommGroup F] [Module K F] [AddCommGroup G] [Module K G]
    (W : Submodule K (F × G)) : Submodule K F :=
  pi1 W

/-- 02.01.02.3：`pairRowSpace` 的本地别名。 -/
abbrev pairRowSpace {q k : Type*} [Fintype q] [Fintype k]
    (H HA : Matrix q k K) : Submodule K ((k → K) × (k → K)) :=
  Q1.Section00_EquivalentReformulation.Subsection03_Projections.RowSpaceForm.pairRowSpace H HA

/-- 02.01.02.4：`U = π_1(W)`。 -/
abbrev projectionU {q n k : Type*} [Fintype q] [Fintype n] [Fintype k]
    (L : Matrix q n K) (N : Matrix n k K) (A : Matrix n n K) :
    Submodule K (k → K) :=
  pi1 (compressedPairSpace L N A)

/-- 02.01.02.2：`row (L M_pair)` 与压缩行对空间 `W` 的坐标桥。 -/
theorem rowSpace_mul_rowPairMatrix_map {ι : Type*} [Fintype ι] {n k : ℕ}
    (L : Matrix ι (Fin n) K) (N : Matrix (Fin n) (Fin k) K)
    (A : Matrix (Fin n) (Fin n) K) :
    (rowSpace (L * rowPairMatrix N A)).map
        Q1.Section02_EquivalentReformulation.Tools.PairBridge.splitEquiv.toLinearMap
      = pairRowSpace (L * N) ((L * A) * N) :=
  Q1.Section02_EquivalentReformulation.Tools.PairBridge.rowSpace_mul_rowPairMatrix_map' L N A

/-- 02.01.02.5：`(5a)` 的投影形式。 -/
theorem condA_via_W {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k]
    (C CA : Matrix p n K) (L LA : Matrix q n K) (N : Matrix n k K)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker) :
    rawAlgebraic C CA L LA ↔
      pi2 (pairRowSpace (L * N) (LA * N)) ≤
        pi1 (pairRowSpace (L * N) (LA * N)) :=
  (Q1.Section00_EquivalentReformulation.Subsection03_Projections.RowSpaceForm.raw_conditions_via_W
    C CA L LA N hN).1

/-- 02.01.02.6：`(5b)` 的投影形式。 -/
theorem condB_via_W {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k]
    (C CA : Matrix p n K) (L LA : Matrix q n K) (N : Matrix n k K)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker) :
    rawSpectral C CA L LA ↔
      ∀ lam : K, Module.finrank K ↥(piLam lam (pairRowSpace (L * N) (LA * N)))
        = Module.finrank K ↥(pi1 (pairRowSpace (L * N) (LA * N))) :=
  (Q1.Section00_EquivalentReformulation.Subsection03_Projections.RowSpaceForm.raw_conditions_via_W
    C CA L LA N hN).2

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
    apply Q1.Section00_EquivalentReformulation.Subsection03_Projections.RowSpaceForm.pi1_eq_pi2_of_spectral
      hcondA
    simpa [W, piLam, Q1.Section00_EquivalentReformulation.Subsection03_Projections.RowSpaceForm.piLam_zero]
      using hcondB 0
  have hrow : rowSpace HA ≤ rowSpace H :=
    (Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion.compressedAlgebraic_iff_rowSpace
      H HA).mp
      ((Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion.rawAlgebraic_iff_compressed
        C CA L LA N hN).mp hA)
  obtain ⟨F, hF⟩ :=
    Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion.exists_factor_of_rowSpace_le
      H HA hrow
  have hlam (lam : K) : piLam lam W ≤ pi1 W := by
    have hpiLam : piLam lam W = rowSpace (lam • H - HA) := by
      simpa [W, piLam] using
        Q1.Section00_EquivalentReformulation.Subsection03_Projections.RowSpaceForm.piLam_pairRowSpace H HA lam
    have hpi1 : pi1 W = rowSpace H := by
      simpa [W, pi1] using
        Q1.Section00_EquivalentReformulation.Subsection03_Projections.RowSpaceForm.pi1_pairRowSpace H HA
    rw [hpiLam, hpi1]
    have hpencil : lam • H - HA = (lam • (1 : Matrix q q K) - F) * H := by
      rw [hF]
      exact Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion.claim3_pencil_eq
        F H lam
    rw [hpencil]
    exact Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion.rowSpace_mul_le
      (lam • (1 : Matrix q q K) - F) H
  refine ⟨h12, fun lam => ?_⟩
  exact Submodule.eq_of_le_of_finrank_eq (hlam lam) (hcondB lam)

/-- 02.01.02.7：有限域上的完整投影等式，含 `U`。 -/
theorem pi1_eq_pi2_eq_pilambda_eq_U' {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k] [DecidableEq q]
    (C CA : Matrix p n K) (L : Matrix q n K) (N : Matrix n k K) (A : Matrix n n K)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker)
    (hA : rawAlgebraic C CA L (L * A)) (hB : rawSpectral C CA L (L * A)) :
    pi1 (compressedPairSpace L N A) =
        pi2 (compressedPairSpace L N A) ∧
      ∀ lam : K, piLam lam (compressedPairSpace L N A) = projectionU L N A := by
  have h := pi1_eq_pi2_eq_pilambda_eq_U C CA L (L * A) N hN hA hB
  simpa [compressedPairSpace, projectionU] using h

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
          Q1.Section00_EquivalentReformulation.Subsection03_Projections.RowSpaceForm.piLam_zero]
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

end Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.SubspaceRepresentation
