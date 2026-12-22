import Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.R01_03_02_ModelRelationsAndReductions.Definitions
import Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.R01_01_01_SystemModel.Main

/-! 01.03.02 的辅助引理：行空间、行置换与把 `C` 块并入行块时的秩条件。 -/

namespace Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.ModelRelationsAndReductions

open Matrix
open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel
open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.InputEncoding
open Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.OtherModels
open Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.ProblemDecomposition
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Tools.Complexity
open Computability


/-- 行置换不改变行空间。 -/
theorem rowSpace_reindex_rows {K : Type*} [Field K] {m m' n : Type*}
    [Fintype m] [Fintype m'] [Fintype n]
    (e : m ≃ m') (M : Matrix m n K) :
    rowSpace (M.reindex e (Equiv.refl n)) = rowSpace M := by
  rw [rowSpace, rowSpace]
  congr 1
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨e.symm i, ?_⟩
    ext j
    simp [Matrix.reindex_apply]
  · rintro ⟨i, rfl⟩
    refine ⟨e i, ?_⟩
    ext j
    simp [Matrix.reindex_apply]

theorem rowSpace_rowStack {m k n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (N : Matrix (Fin k) (Fin n) ℝ) :
    rowSpace (rowStack M N) = rowSpace M ⊔ rowSpace N := by
  rw [rowStack, rowSpace_reindex_rows, rowSpace_fromRows]

/-- 矩阵束的行空间包含在 `rowSpace X ⊔ rowSpace (X * A)` 中。 -/
theorem rowSpace_pencil_le_sup {K : Type*} [Field K] {q n : Type*}
    [Fintype q] [Fintype n]
    (X : Matrix q n K) (A : Matrix n n K) (z : K) :
    rowSpace (z • X - X * A) ≤ rowSpace X ⊔ rowSpace (X * A) := by
  classical
  rw [rowSpace, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have h1 : z • X i ∈ rowSpace X :=
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h2 : (X * A) i ∈ rowSpace (X * A) := Submodule.subset_span ⟨i, rfl⟩
  change z • X i - (X * A) i ∈ rowSpace X ⊔ rowSpace (X * A)
  exact Submodule.sub_mem _ (Submodule.mem_sup_left h1) (Submodule.mem_sup_right h2)

/-- 复化后的两条秩条件在把 `C` 块并入行块前后等价。 -/
theorem rawConditions_fromRows_C {p n q : Type*} [Fintype p] [Fintype q] [Fintype n]
    (C : Matrix p n ℂ) (A : Matrix n n ℂ) (L : Matrix q n ℂ) :
    (rawAlgebraic C (C * A) L (L * A) ∧ rawSpectral C (C * A) L (L * A)) ↔
      (rawAlgebraic C (C * A) (Matrix.fromRows C L) ((Matrix.fromRows C L) * A) ∧
        rawSpectral C (C * A) (Matrix.fromRows C L) ((Matrix.fromRows C L) * A)) := by
  classical
  let D : Matrix (p ⊕ p) n ℂ := Matrix.fromRows (C * A) C
  have hC : rowSpace C ≤ rowSpace D := by
    dsimp [D]
    rw [rowSpace_fromRows]
    exact le_sup_right
  have hCA : rowSpace (C * A) ≤ rowSpace D := by
    dsimp [D]
    rw [rowSpace_fromRows]
    exact le_sup_left
  have hD : rowSpace D = rowSpace (C * A) ⊔ rowSpace C := by
    dsimp [D]
    rw [rowSpace_fromRows]
  have hMsup : rowSpace (Matrix.fromRows C L) ⊔ rowSpace D = rowSpace L ⊔ rowSpace D := by
    rw [rowSpace_fromRows, sup_assoc, sup_eq_right.mpr (hC.trans le_sup_right)]
  constructor
  · rintro ⟨ha, hs⟩
    have haL : rowSpace (L * A) ≤ rowSpace L ⊔ rowSpace D :=
      (rawAlgebraic_iff_rowSpace (L := L) (A := A) (D := D)).mp
        (by simpa [rawAlgebraic, D] using ha)
    have hsL := (rawSpectral_iff_finrank (L := L) (A := A) (D := D)).mp
      (by simpa [rawSpectral, D] using hs)
    constructor
    · unfold rawAlgebraic
      rw [rawAlgebraic_iff_rowSpace]
      rw [Matrix.fromRows_mul, rowSpace_fromRows, hMsup]
      exact sup_le (hCA.trans le_sup_right) haL
    · unfold rawSpectral
      rw [rawSpectral_iff_finrank]
      intro z
      have hzC : rowSpace (z • C - C * A) ≤ rowSpace D := by
        exact (rowSpace_pencil_le_sup C A z).trans (sup_le hC hCA)
      have hz : rowSpace (z • Matrix.fromRows C L - Matrix.fromRows C L * A) ⊔ rowSpace D =
          rowSpace (z • L - L * A) ⊔ rowSpace D := by
        rw [Matrix.fromRows_mul, fromRows_smul, fromRows_sub, rowSpace_fromRows,
          rowSpace_fromRows]
        rw [← hD]
        rw [sup_assoc, sup_eq_right.mpr (hzC.trans le_sup_right)]
      rw [hz, hMsup]
      exact hsL z
  · rintro ⟨ha, hs⟩
    have haM : rowSpace (Matrix.fromRows C L * A) ≤
        rowSpace (Matrix.fromRows C L) ⊔ rowSpace D :=
      (rawAlgebraic_iff_rowSpace (L := Matrix.fromRows C L) (A := A) (D := D)).mp
        (by simpa [rawAlgebraic, D] using ha)
    have haM' : rowSpace (C * A) ⊔ rowSpace (L * A) ≤ rowSpace L ⊔ rowSpace D := by
      have h := haM
      rw [Matrix.fromRows_mul, rowSpace_fromRows, hMsup] at h
      exact h
    have haL : rowSpace (L * A) ≤ rowSpace L ⊔ rowSpace D :=
      (le_sup_right : rowSpace (L * A) ≤ rowSpace (C * A) ⊔ rowSpace (L * A)).trans haM'
    have hsM := (rawSpectral_iff_finrank (L := Matrix.fromRows C L) (A := A) (D := D)).mp
      (by simpa [rawSpectral, D] using hs)
    have hsL : ∀ z : ℂ, Module.finrank ℂ
        ↥(rowSpace (z • L - L * A) ⊔ rowSpace D) =
        Module.finrank ℂ ↥(rowSpace L ⊔ rowSpace D) := by
      intro z
      have hzM := hsM z
      have hzC : rowSpace (z • C - C * A) ≤ rowSpace D := by
        exact (rowSpace_pencil_le_sup C A z).trans (sup_le hC hCA)
      have hz : rowSpace (z • Matrix.fromRows C L - Matrix.fromRows C L * A) ⊔ rowSpace D =
          rowSpace (z • L - L * A) ⊔ rowSpace D := by
        rw [Matrix.fromRows_mul, fromRows_smul, fromRows_sub, rowSpace_fromRows,
          rowSpace_fromRows]
        rw [← hD]
        rw [sup_assoc, sup_eq_right.mpr (hzC.trans le_sup_right)]
      rw [← hz, hzM, hMsup]
    constructor
    · unfold rawAlgebraic
      rw [rawAlgebraic_iff_rowSpace]
      exact haL
    · unfold rawSpectral
      rw [rawSpectral_iff_finrank]
      exact hsL

/-- 把 `C` 块并入行块前后，实数两条秩条件等价。 -/
theorem rankConditions_fromRows_C {p n : ℕ} {qType : Type*} [Fintype qType]
    (C : Matrix (Fin p) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (L : Matrix qType (Fin n) ℝ) :
    (rankConditionA C A L ∧ rankConditionB C A L) ↔
      (rankConditionA C A (Matrix.fromRows C L) ∧
        rankConditionB C A (Matrix.fromRows C L)) := by
  classical
  rw [rankConditionA_iff_complex, rankConditionB_iff_complex,
    rankConditionA_iff_complex, rankConditionB_iff_complex]
  have hraw := rawConditions_fromRows_C (complexify C) (complexify A) (complexify L)
  simpa [complexify_fromRows] using hraw

end Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.ModelRelationsAndReductions
