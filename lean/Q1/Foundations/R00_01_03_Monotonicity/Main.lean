import Q1.Foundations.R00_01_02_CompressionCriterion.Definitions
import Q1.Foundations.R00_01_03_Monotonicity.Auxiliary

/-!
`Q1/Foundations/R00_01_03_Monotonicity/Main.lean`

00.01.03 阶数单调性：`DEC(q) ⟹ DEC(q+1)`（结论 4）。
证明方式：补一个零行，用行空间刻画说明两个条件不变。
-/

namespace Q1.Foundations.Monotonicity

open Matrix
open Q1.Foundations.CompressionCriterion

variable {K : Type*} [Field K]

/-- `r` 个自由行的 `DEC`：存在 `R`，使 `L = [L₀; R]` 满足 (5a)(5b)。 -/
def DEC {p r0 n : ℕ}
    (C : Matrix (Fin p) (Fin n) K) (A : Matrix (Fin n) (Fin n) K)
    (L0 : Matrix (Fin r0) (Fin n) K) (r : ℕ) : Prop :=
  ∃ R : Matrix (Fin r) (Fin n) K,
    let L := Matrix.fromRows L0 R
    rawAlgebraic C (C * A) L (L * A) ∧ rawSpectral C (C * A) L (L * A)

/-- (5a) 的行空间形式（带尾部块 `D`）。 -/
theorem rawAlgebraic_iff_rowSpace {q d n : Type*} [Fintype q] [Fintype d] [Fintype n]
    (L : Matrix q n K) (A : Matrix n n K) (D : Matrix d n K) :
    (Matrix.rank (Matrix.fromRows (L * A) (Matrix.fromRows L D))
        = Matrix.rank (Matrix.fromRows L D))
      ↔ rowSpace (L * A) ≤ rowSpace L ⊔ rowSpace D := by
  rw [rank_fromRows_eq_rank_iff, rowSpace_fromRows]

/-- (5b) 的行空间形式：两侧都含 `D`，故写成 `finrank` 等式。 -/
theorem rawSpectral_iff_finrank {q d n : Type*} [Fintype q] [Fintype d] [Fintype n]
    (L : Matrix q n K) (A : Matrix n n K) (D : Matrix d n K) :
    (∀ z : K, Matrix.rank (Matrix.fromRows (z • L - L * A) D)
        = Matrix.rank (Matrix.fromRows L D))
      ↔ ∀ z : K, Module.finrank K ↥(rowSpace (z • L - L * A)
            ⊔ rowSpace D)
          = Module.finrank K ↥(rowSpace L ⊔ rowSpace D) := by
  constructor
  · intro h z
    rw [← rowSpace_fromRows (z • L - L * A) D,
      ← rowSpace_fromRows L D,
      ← rank_eq_finrank_rowSpace (Matrix.fromRows (z • L - L * A) D),
      ← rank_eq_finrank_rowSpace (Matrix.fromRows L D)]
    exact h z
  · intro h z
    have hz := h z
    rw [← rowSpace_fromRows (z • L - L * A) D,
      ← rowSpace_fromRows L D,
      ← rank_eq_finrank_rowSpace (Matrix.fromRows (z • L - L * A) D),
      ← rank_eq_finrank_rowSpace (Matrix.fromRows L D)] at hz
    exact hz

/-- 两个条件只依赖三个行空间。 -/
theorem rawConditions_congr {q q' d n : Type*} [Fintype q] [Fintype q']
    [Fintype d] [Fintype n]
    (L : Matrix q n K) (L' : Matrix q' n K) (A : Matrix n n K) (D : Matrix d n K)
    (hL : rowSpace L = rowSpace L')
    (hLA : rowSpace (L * A) = rowSpace (L' * A))
    (hpen : ∀ z : K, rowSpace (z • L - L * A)
      = rowSpace (z • L' - L' * A)) :
    ((Matrix.rank (Matrix.fromRows (L * A) (Matrix.fromRows L D))
        = Matrix.rank (Matrix.fromRows L D))
      ∧ (∀ z : K, Matrix.rank (Matrix.fromRows (z • L - L * A) D)
          = Matrix.rank (Matrix.fromRows L D)))
    ↔ ((Matrix.rank (Matrix.fromRows (L' * A) (Matrix.fromRows L' D))
        = Matrix.rank (Matrix.fromRows L' D))
      ∧ (∀ z : K, Matrix.rank (Matrix.fromRows (z • L' - L' * A) D)
          = Matrix.rank (Matrix.fromRows L' D))) := by
  rw [rawAlgebraic_iff_rowSpace L A D, rawAlgebraic_iff_rowSpace L' A D,
    rawSpectral_iff_finrank L A D, rawSpectral_iff_finrank L' A D]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [← hLA, ← hL]
      exact h1
    · intro z
      rw [← hpen z, ← hL]
      exact h2 z
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [hLA, hL]
      exact h1
    · intro z
      rw [hpen z, hL]
      exact h2 z

/-- **结论 4**：`DEC(q) ⟹ DEC(q+1)`，补一个零行。 -/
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

end Q1.Foundations.Monotonicity
