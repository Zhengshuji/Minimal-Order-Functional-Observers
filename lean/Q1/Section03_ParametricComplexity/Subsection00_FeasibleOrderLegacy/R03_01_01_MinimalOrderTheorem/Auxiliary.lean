import Q1.Section00_EquivalentReformulation.Subsection01_Compression.R00_01_02_CompressionCriterion.Definitions
import Q1.Tools.RowSpace

/-!
`Q1/Section01_OrderProperties/Subsection01_Monotonicity/R01_01_01_OrderMonotonicity/Auxiliary.lean`

04.01.01 的辅助层：补零行不改变秩/行空间；两个条件只依赖
`rowSpace L`、`rowSpace (L * A)`、`rowSpace (z • L − L * A)`。
-/

namespace Q1.Section03_ParametricComplexity.Subsection00_FeasibleOrderLegacy.MinimalOrderTheorem

open Matrix
open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion

variable {K : Type*} [Field K]

/-- [Lemma] 零矩阵的行空间是 `⊥`。 -/
theorem rowSpace_zero {c n : Type*} [Fintype c] [Fintype n] :
    rowSpace (0 : Matrix c n K) = ⊥ := by
  rw [rowSpace]
  apply Submodule.span_eq_bot.mpr
  rintro x ⟨i, rfl⟩
  rfl

/-- [Lemma] 补零行不改变行空间。 -/
theorem rowSpace_fromRows_zero {p c n : Type*} [Fintype p] [Fintype c] [Fintype n]
    (M : Matrix p n K) :
    rowSpace (Matrix.fromRows M (0 : Matrix c n K)) = rowSpace M := by
  rw [rowSpace_fromRows, rowSpace_zero, sup_bot_eq]

/-- [Lemma] 补零行不改变秩。 -/
theorem rank_fromRows_zero {p c n : Type*} [Fintype p] [Fintype c] [Fintype n]
    (M : Matrix p n K) :
    (Matrix.fromRows M (0 : Matrix c n K)).rank = M.rank := by
  rw [rank_eq_finrank_rowSpace, rank_eq_finrank_rowSpace, rowSpace_fromRows_zero]

/-- [Lemma] `fromRows` 与右乘交换。 -/
theorem fromRows_zero_mul {q c n p : Type*} [Fintype n]
    (L : Matrix q n K) (A : Matrix n p K) :
    (Matrix.fromRows L (0 : Matrix c n K)) * A
      = Matrix.fromRows (L * A) (0 : Matrix c p K) := by
  rw [Matrix.fromRows_mul, Matrix.zero_mul]

/-- [Lemma] 标量作用逐块。 -/
theorem fromRows_smul {m₁ m₂ n : Type*} (c : K)
    (A₁ : Matrix m₁ n K) (A₂ : Matrix m₂ n K) :
    c • Matrix.fromRows A₁ A₂ = Matrix.fromRows (c • A₁) (c • A₂) := by
  ext (i | i) j <;> simp

/-- [Lemma] 减法逐块。 -/
theorem fromRows_sub {m₁ m₂ n : Type*}
    (A₁ B₁ : Matrix m₁ n K) (A₂ B₂ : Matrix m₂ n K) :
    Matrix.fromRows A₁ A₂ - Matrix.fromRows B₁ B₂ = Matrix.fromRows (A₁ - B₁) (A₂ - B₂) := by
  ext (i | i) j <;> simp

/-- [Lemma] `z • L' − L' A` 在补零行后仍是补零行。 -/
theorem fromRows_zero_pencil {q c n : Type*} [Fintype q] [Fintype c] [Fintype n]
    (L : Matrix q n K) (A : Matrix n n K) (z : K) :
    z • Matrix.fromRows L (0 : Matrix c n K)
        - Matrix.fromRows L (0 : Matrix c n K) * A
      = Matrix.fromRows (z • L - L * A) (0 : Matrix c n K) := by
  rw [fromRows_zero_mul, fromRows_smul, fromRows_sub]
  simp

/-- [Lemma] 乘积的第 `i` 行是 `vecMul`。 -/
theorem row_mul_eq_vecMul {p m n : Type*} [Fintype p] [Fintype m] [Fintype n]
    (X : Matrix p m K) (A : Matrix m n K) (i : p) :
    (X * A) i = Matrix.vecMul (X i) A := by
  ext j
  rw [Matrix.vecMul_apply_eq_sum, Matrix.mul_apply]

/-- [Lemma] `row (X A)` 是 `row X` 在 `vecMul · A` 下的像。 -/
theorem rowSpace_mul_eq_map {p m n : Type*} [Fintype p] [Fintype m] [Fintype n]
    (X : Matrix p m K) (A : Matrix m n K) :
    rowSpace (X * A) = (rowSpace X).map (Matrix.vecMulLinear A) := by
  change Submodule.span K (Set.range (fun i : p => (X * A) i))
    = (Submodule.span K (Set.range (fun i : p => X i))).map (Matrix.vecMulLinear A)
  rw [Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨X i, ⟨i, rfl⟩, by
      rw [Matrix.vecMulLinear_apply]
      exact (row_mul_eq_vecMul X A i).symm⟩
  · rintro ⟨y, ⟨i, rfl⟩, hy⟩
    refine ⟨i, ?_⟩
    show (X * A) i = x
    rw [row_mul_eq_vecMul, ← Matrix.vecMulLinear_apply]
    exact hy

/-- [Lemma] 矩阵束 `z X − X A` 的行空间是 `row X` 在 `u ↦ z u − vecMul u A` 下的像。 -/
theorem rowSpace_pencil_eq_map {p n : Type*} [Fintype p] [Fintype n]
    (X : Matrix p n K) (A : Matrix n n K) (z : K) :
    rowSpace (z • X - X * A)
      = (rowSpace X).map
          (z • (LinearMap.id : (n → K) →ₗ[K] (n → K)) - Matrix.vecMulLinear A) := by
  change Submodule.span K (Set.range (fun i : p => (z • X - X * A) i))
    = (Submodule.span K (Set.range (fun i : p => X i))).map
        (z • LinearMap.id - Matrix.vecMulLinear A)
  rw [Submodule.map_span]
  congr 1
  have hrow : ∀ i : p, (z • X - X * A) i
      = (z • (LinearMap.id : (n → K) →ₗ[K] (n → K)) - Matrix.vecMulLinear A) (X i) := by
    intro i
    rw [show (z • X - X * A) i = z • X i - (X * A) i from rfl, row_mul_eq_vecMul]
    simp [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨X i, ⟨i, rfl⟩, (hrow i).symm⟩
  · rintro ⟨y, ⟨i, rfl⟩, hy⟩
    exact ⟨i, by rw [← hy]; exact hrow i⟩

/-- [Lemma] 行空间相等时，右乘后的行空间相等。 -/
theorem rowSpace_mul_congr {p p' m n : Type*} [Fintype p] [Fintype p']
    [Fintype m] [Fintype n] {X : Matrix p m K} {Y : Matrix p' m K}
    (h : rowSpace X = rowSpace Y) (A : Matrix m n K) :
    rowSpace (X * A) = rowSpace (Y * A) := by
  rw [rowSpace_mul_eq_map X A, rowSpace_mul_eq_map Y A, h]

/-- [Lemma] 行空间相等时，矩阵束的行空间相等。 -/
theorem rowSpace_pencil_congr {p p' n : Type*} [Fintype p] [Fintype p'] [Fintype n]
    {X : Matrix p n K} {Y : Matrix p' n K}
    (h : rowSpace X = rowSpace Y) (A : Matrix n n K) (z : K) :
    rowSpace (z • X - X * A) = rowSpace (z • Y - Y * A) := by
  rw [rowSpace_pencil_eq_map X A z, rowSpace_pencil_eq_map Y A z, h]

/-- [Lemma] (5a) 的行空间形式（带尾部块 `D`）。 -/
theorem rawAlgebraic_iff_rowSpace {q d n : Type*} [Fintype q] [Fintype d] [Fintype n]
    (L : Matrix q n K) (A : Matrix n n K) (D : Matrix d n K) :
    (Matrix.rank (Matrix.fromRows (L * A) (Matrix.fromRows L D))
        = Matrix.rank (Matrix.fromRows L D))
      ↔ rowSpace (L * A) ≤ rowSpace L ⊔ rowSpace D := by
  rw [rank_fromRows_eq_rank_iff, rowSpace_fromRows]

/-- [Lemma] (5b) 的行空间形式：两侧都含 `D`，故写成 `finrank` 等式。 -/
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

/-- [Lemma] 两个条件只依赖三个行空间。 -/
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

end Q1.Section03_ParametricComplexity.Subsection00_FeasibleOrderLegacy.MinimalOrderTheorem
