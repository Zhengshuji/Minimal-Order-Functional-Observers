import Q1.Section04_MinimalOrder.Subsection01_MinimalOrderTheorem.R04_01_01_MinimalOrderTheorem.Auxiliary
import Q1.Section04_MinimalOrder.Subsection01_MinimalOrderTheorem.R04_01_01_MinimalOrderTheorem.Definitions

/-!
Formalization of the Main Theorem of 04.01.01: `DEC(r) → DEC(r+1)` by adding a zero row.
-/

namespace Q1.Section04_MinimalOrder.Subsection01_MinimalOrderTheorem.MinimalOrder

open Matrix
open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion

variable {K : Type*} [Field K]

/-- [Main Theorem] **结论 4**：`DEC(q) ⟹ DEC(q+1)`，补一个零行。 -/
theorem DEC_succ {p r0 n : ℕ} (C : Matrix (Fin p) (Fin n) K)
    (A : Matrix (Fin n) (Fin n) K) (L0 : Matrix (Fin r0) (Fin n) K) (r : ℕ) :
    DEC C A L0 r → DEC C A L0 (r + 1) := by
  classical
  rintro ⟨R, hcond⟩
  let R' : Matrix (Fin (r + 1)) (Fin n) K :=
    Matrix.of (fun (i : Fin (r + 1)) (j : Fin n) =>
      if h : (i : ℕ) < r then R ⟨i, h⟩ j else 0)
  have hgen : ∀ (i : Fin (r + 1)) (h : (i : ℕ) < r), R' i = R ⟨i, h⟩ := by
    intro i h
    ext k
    simp only [R', Matrix.of_apply]
    rw [dite_eq_left h]
  have hgen0 : ∀ (i : Fin (r + 1)), ¬ ((i : ℕ) < r) → R' i = 0 := by
    intro i h
    ext k
    simp only [R', Matrix.of_apply]
    rw [dite_eq_right h]
    simp
  have hR' : rowSpace R' = rowSpace R := by
    apply le_antisymm
    · rw [rowSpace, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      show R' i ∈ rowSpace R
      by_cases h : (i : ℕ) < r
      · rw [hgen i h]
        exact Submodule.subset_span ⟨⟨i, h⟩, rfl⟩
      · rw [hgen0 i h]
        exact Submodule.zero_mem _
    · rw [rowSpace, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      show R j ∈ rowSpace R'
      have hlt : (j : ℕ) < r + 1 := Nat.lt_succ_of_lt j.isLt
      have key : R' ⟨j, hlt⟩ = R j := by
        have h1 := hgen ⟨j, hlt⟩ j.isLt
        simpa using h1
      rw [← key]
      exact Submodule.subset_span ⟨⟨j, hlt⟩, rfl⟩
  let L : Matrix (Fin r0 ⊕ Fin r) (Fin n) K := Matrix.fromRows L0 R
  let L' : Matrix (Fin r0 ⊕ Fin (r + 1)) (Fin n) K := Matrix.fromRows L0 R'
  let D : Matrix (Fin p ⊕ Fin p) (Fin n) K := Matrix.fromRows (C * A) C
  have hLR : rowSpace L' = rowSpace L := by
    dsimp only [L, L']
    rw [rowSpace_fromRows, rowSpace_fromRows, hR']
  have hLAmul : rowSpace (L' * A) = rowSpace (L * A) := rowSpace_mul_congr hLR A
  have hpen : ∀ z : K, rowSpace (z • L' - L' * A)
      = rowSpace (z • L - L * A) := fun z => rowSpace_pencil_congr hLR A z
  refine ⟨R', ?_⟩
  exact (rawConditions_congr L L' A D hLR.symm hLAmul.symm (fun z => (hpen z).symm)).mp hcond

end Q1.Section04_MinimalOrder.Subsection01_MinimalOrderTheorem.MinimalOrder
