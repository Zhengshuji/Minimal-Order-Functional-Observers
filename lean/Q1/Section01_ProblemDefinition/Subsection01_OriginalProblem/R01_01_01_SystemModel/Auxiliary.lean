import Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.R01_01_01_SystemModel.Definitions
import Q1.Tools.RowSpace

/-!
`Q1/Section01_ProblemDefinition/Subsection01_OriginalProblem/R01_01_01_SystemModel/Auxiliary.lean`

通用行空间事实：补零行、行空间替换、$(5a)/(5b)$ 只依赖行空间，以及实矩阵复化后的行空间比较。
-/

namespace Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel

open Matrix
open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion

variable {K : Type*} [Field K]

/-- 零矩阵的行空间是 `⊥`。 -/
theorem rowSpace_zero {c n : Type*} [Fintype c] [Fintype n] :
    rowSpace (0 : Matrix c n K) = ⊥ := by
  rw [rowSpace]
  apply Submodule.span_eq_bot.mpr
  rintro x ⟨i, rfl⟩
  rfl

/-- 补零行不改变行空间。 -/
theorem rowSpace_fromRows_zero {p c n : Type*} [Fintype p] [Fintype c] [Fintype n]
    (M : Matrix p n K) :
    rowSpace (Matrix.fromRows M (0 : Matrix c n K)) = rowSpace M := by
  rw [rowSpace_fromRows, rowSpace_zero, sup_bot_eq]

/-- 补零行不改变秩。 -/
theorem rank_fromRows_zero {p c n : Type*} [Fintype p] [Fintype c] [Fintype n]
    (M : Matrix p n K) :
    (Matrix.fromRows M (0 : Matrix c n K)).rank = M.rank := by
  rw [rank_eq_finrank_rowSpace, rank_eq_finrank_rowSpace, rowSpace_fromRows_zero]

/-- `fromRows` 与右乘交换。 -/
theorem fromRows_zero_mul {q c n p : Type*} [Fintype n]
    (L : Matrix q n K) (A : Matrix n p K) :
    (Matrix.fromRows L (0 : Matrix c n K)) * A
      = Matrix.fromRows (L * A) (0 : Matrix c p K) := by
  rw [Matrix.fromRows_mul, Matrix.zero_mul]

/-- 标量作用逐块。 -/
theorem fromRows_smul {m₁ m₂ n : Type*} (c : K)
    (A₁ : Matrix m₁ n K) (A₂ : Matrix m₂ n K) :
    c • Matrix.fromRows A₁ A₂ = Matrix.fromRows (c • A₁) (c • A₂) := by
  ext (i | i) j <;> simp

/-- 减法逐块。 -/
theorem fromRows_sub {m₁ m₂ n : Type*}
    (A₁ B₁ : Matrix m₁ n K) (A₂ B₂ : Matrix m₂ n K) :
    Matrix.fromRows A₁ A₂ - Matrix.fromRows B₁ B₂ = Matrix.fromRows (A₁ - B₁) (A₂ - B₂) := by
  ext (i | i) j <;> simp

/-- 补零行后的矩阵束仍是补零行。 -/
theorem fromRows_zero_pencil {q c n : Type*} [Fintype q] [Fintype c] [Fintype n]
    (L : Matrix q n K) (A : Matrix n n K) (z : K) :
    z • Matrix.fromRows L (0 : Matrix c n K)
        - Matrix.fromRows L (0 : Matrix c n K) * A
      = Matrix.fromRows (z • L - L * A) (0 : Matrix c n K) := by
  rw [fromRows_zero_mul, fromRows_smul, fromRows_sub]
  simp

/-- 乘积的每一行是行向量右乘。 -/
theorem row_mul_eq_vecMul {p m n : Type*} [Fintype p] [Fintype m] [Fintype n]
    (X : Matrix p m K) (A : Matrix m n K) (i : p) :
    (X * A) i = Matrix.vecMul (X i) A := by
  ext j
  rw [Matrix.vecMul_apply_eq_sum, Matrix.mul_apply]

/-- 右乘矩阵在行空间上的像。 -/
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

/-- 矩阵束的行空间是行空间在 `u ↦ z u - u A` 下的像。 -/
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

/-- 行空间相等时，右乘后的行空间相等。 -/
theorem rowSpace_mul_congr {p p' m n : Type*} [Fintype p] [Fintype p']
    [Fintype m] [Fintype n] {X : Matrix p m K} {Y : Matrix p' m K}
    (h : rowSpace X = rowSpace Y) (A : Matrix m n K) :
    rowSpace (X * A) = rowSpace (Y * A) := by
  rw [rowSpace_mul_eq_map X A, rowSpace_mul_eq_map Y A, h]

/-- 行空间相等时，矩阵束的行空间相等。 -/
theorem rowSpace_pencil_congr {p p' n : Type*} [Fintype p] [Fintype p'] [Fintype n]
    {X : Matrix p n K} {Y : Matrix p' n K}
    (h : rowSpace X = rowSpace Y) (A : Matrix n n K) (z : K) :
    rowSpace (z • X - X * A) = rowSpace (z • Y - Y * A) := by
  rw [rowSpace_pencil_eq_map X A z, rowSpace_pencil_eq_map Y A z, h]

/-- $(5a)$ 的行空间形式（带尾部块）。 -/
theorem rawAlgebraic_iff_rowSpace {q d n : Type*} [Fintype q] [Fintype d] [Fintype n]
    (L : Matrix q n K) (A : Matrix n n K) (D : Matrix d n K) :
    (Matrix.rank (Matrix.fromRows (L * A) (Matrix.fromRows L D))
        = Matrix.rank (Matrix.fromRows L D))
      ↔ rowSpace (L * A) ≤ rowSpace L ⊔ rowSpace D := by
  rw [rank_fromRows_eq_rank_iff, rowSpace_fromRows]

/-- $(5b)$ 的行空间形式：两侧都含尾部块。 -/
theorem rawSpectral_iff_finrank {q d n : Type*} [Fintype q] [Fintype d] [Fintype n]
    (L : Matrix q n K) (A : Matrix n n K) (D : Matrix d n K) :
    (∀ z : K, Matrix.rank (Matrix.fromRows (z • L - L * A) D)
        = Matrix.rank (Matrix.fromRows L D))
      ↔ ∀ z : K, Module.finrank K ↥(rowSpace (z • L - L * A) ⊔ rowSpace D)
          = Module.finrank K ↥(rowSpace L ⊔ rowSpace D) := by
  constructor
  · intro h z
    rw [← rowSpace_fromRows (z • L - L * A) D, ← rowSpace_fromRows L D,
      ← rank_eq_finrank_rowSpace (Matrix.fromRows (z • L - L * A) D),
      ← rank_eq_finrank_rowSpace (Matrix.fromRows L D)]
    exact h z
  · intro h z
    have hz := h z
    rw [← rowSpace_fromRows (z • L - L * A) D, ← rowSpace_fromRows L D,
      ← rank_eq_finrank_rowSpace (Matrix.fromRows (z • L - L * A) D),
      ← rank_eq_finrank_rowSpace (Matrix.fromRows L D)] at hz
    exact hz

/-- 两条秩条件只依赖三个行空间。 -/
theorem rawConditions_congr {q q' d n : Type*} [Fintype q] [Fintype q']
    [Fintype d] [Fintype n]
    {L : Matrix q n K} {L' : Matrix q' n K} {A : Matrix n n K} {D : Matrix d n K}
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

/-- 实向量逐项复化是 `ℂ`-标量与实线性组合相容的映射；这里只使用逐项映射。 -/
def complexifyVec {n : ℕ} (v : Fin n → ℝ) : Fin n → ℂ :=
  fun j => (v j : ℂ)

/-- 复化与矩阵乘积相容。 -/
theorem complexify_mul {m : Type*} {n : ℕ} (M : Matrix m (Fin n) ℝ)
    (N : Matrix (Fin n) (Fin n) ℝ) :
    complexify (M * N) = complexify M * complexify N := by
  ext i j
  simp [complexify, Matrix.mul_apply, map_sum, map_mul]

/-- 实数秩条件与复化矩阵上的原始秩条件相同（代数部分）。 -/
theorem rankConditionA_iff_complex {p n : ℕ} {qType : Type*} [Fintype qType]
    (C : Matrix (Fin p) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (L : Matrix qType (Fin n) ℝ) :
    rankConditionA C A L ↔
      rawAlgebraic (complexify C) (complexify C * complexify A)
        (complexify L) (complexify L * complexify A) := by
  unfold rankConditionA
  rw [complexify_mul C A, complexify_mul L A]

/-- 实数秩条件与复化矩阵上的原始秩条件相同（谱部分）。 -/
theorem rankConditionB_iff_complex {p n : ℕ} {qType : Type*} [Fintype qType]
    (C : Matrix (Fin p) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (L : Matrix qType (Fin n) ℝ) :
    rankConditionB C A L ↔
      rawSpectral (complexify C) (complexify C * complexify A)
        (complexify L) (complexify L * complexify A) := by
  unfold rankConditionB
  rw [complexify_mul C A, complexify_mul L A]

/-- 复化与行堆叠相容。 -/
theorem complexify_fromRows {m m' : Type*} {n : ℕ} [Fintype m] [Fintype m']
    (M : Matrix m (Fin n) ℝ) (N : Matrix m' (Fin n) ℝ) :
    complexify (Matrix.fromRows M N) =
      Matrix.fromRows (complexify M) (complexify N) := by
  ext i j
  cases i <;> rfl

/-- 复化矩阵的行与逐项复化行一致。 -/
theorem complexify_apply {m : Type*} {n : ℕ} (M : Matrix m (Fin n) ℝ) (i : m) :
    complexify M i = complexifyVec (M i) := by
  ext j
  rfl

/-- 复化与 `vecMul` 相容。 -/
theorem complexify_vecMul {m : Type*} [Fintype m] {n : ℕ} (u : m → ℝ)
    (M : Matrix m (Fin n) ℝ) :
    complexifyVec (Matrix.vecMul u M)
      = Matrix.vecMul (fun i => (u i : ℂ)) (complexify M) := by
  funext j
  simp [complexifyVec, complexify, Matrix.vecMul_apply_eq_sum, Matrix.map_apply,
    Finset.sum_apply, map_sum, mul_comm]

/-- 复化与可观测块矩阵相容。 -/
theorem complexify_observabilityRows {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    complexify (observabilityRows A C) =
      observabilityRows (complexify A) (complexify C) := by
  funext k j
  have hpow : ∀ t : ℕ,
      complexify (C * A ^ t) = complexify C * (complexify A) ^ t := by
    intro t
    induction t with
    | zero => simp [complexify]
    | succ t ih =>
        rw [pow_succ, ← Matrix.mul_assoc, complexify_mul, ih, pow_succ, Matrix.mul_assoc]
  have h := congrFun (congrFun (hpow (k.1 : ℕ)) k.2) j
  simpa [observabilityRows, complexify] using h

/-- 实矩阵复化不改变行空间：两矩阵实行空间相等，则复化后的复行空间相等。 -/
theorem rowSpace_complexify_eq_of_rowSpace_eq {m m' : Type*} [Fintype m] [Fintype m'] {n : ℕ}
    {M : Matrix m (Fin n) ℝ} {N : Matrix m' (Fin n) ℝ} (h : rowSpace M = rowSpace N) :
    rowSpace (complexify M) = rowSpace (complexify N) := by
  classical
  apply le_antisymm
  · rw [rowSpace, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change complexify M i ∈ rowSpace (complexify N)
    have hi : M i ∈ rowSpace N := by
      rw [← h]
      exact Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨u, hu⟩ := (mem_rowSpace_iff_exists_vecMul N (M i)).mp hi
    have hmap : complexifyVec (M i) = complexifyVec (Matrix.vecMul u N) := by
      rw [hu]
    rw [complexify_vecMul] at hmap
    have hrow : complexify M i = Matrix.vecMul (fun j => (u j : ℂ)) (complexify N) := by
      simpa [complexify_apply, complexifyVec] using hmap
    rw [hrow]
    exact (mem_rowSpace_iff_exists_vecMul (complexify N) _).mpr
      ⟨fun j => (u j : ℂ), rfl⟩
  · rw [rowSpace, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change complexify N i ∈ rowSpace (complexify M)
    have hi : N i ∈ rowSpace M := by
      rw [h]
      exact Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨u, hu⟩ := (mem_rowSpace_iff_exists_vecMul M (N i)).mp hi
    have hmap : complexifyVec (N i) = complexifyVec (Matrix.vecMul u M) := by
      rw [hu]
    rw [complexify_vecMul] at hmap
    have hrow : complexify N i = Matrix.vecMul (fun j => (u j : ℂ)) (complexify M) := by
      simpa [complexify_apply, complexifyVec] using hmap
    rw [hrow]
    exact (mem_rowSpace_iff_exists_vecMul (complexify M) _).mpr
      ⟨fun j => (u j : ℂ), rfl⟩

/-- 两条秩条件在实行空间相同的两个行块之间等价。 -/
theorem rankConditions_congr_of_rowSpace_eq {p n : ℕ} {qType qType' : Type*}
    [Fintype qType] [Fintype qType']
    (C : Matrix (Fin p) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    {L : Matrix qType (Fin n) ℝ} {L' : Matrix qType' (Fin n) ℝ}
    (hL : rowSpace L = rowSpace L') :
    (rankConditionA C A L ∧ rankConditionB C A L) ↔
      (rankConditionA C A L' ∧ rankConditionB C A L') := by
  classical
  let Cc := complexify C
  let Ac := complexify A
  let Lc := complexify L
  let Lc' := complexify L'
  have hrow : rowSpace Lc = rowSpace Lc' := rowSpace_complexify_eq_of_rowSpace_eq hL
  have hrowA : rowSpace (Lc * Ac) = rowSpace (Lc' * Ac) := rowSpace_mul_congr hrow Ac
  have hpen : ∀ z : ℂ,
      rowSpace (z • Lc - Lc * Ac) = rowSpace (z • Lc' - Lc' * Ac) :=
    fun z => rowSpace_pencil_congr hrow Ac z
  have hraw := rawConditions_congr
    (L := Lc) (L' := Lc') (A := Ac) (D := Matrix.fromRows (Cc * Ac) Cc) hrow hrowA hpen
  rw [rankConditionA_iff_complex, rankConditionB_iff_complex,
    rankConditionA_iff_complex, rankConditionB_iff_complex]
  exact hraw

theorem minOfNatSet_eq_top_iff (S : Set ℕ) :
    minOfNatSet S = ⊤ ↔ ¬ ∃ n, n ∈ S := by
  classical
  unfold minOfNatSet
  by_cases h : ∃ n, n ∈ S
  · simp [h]
  · simp [h]

theorem minOfNatSet_le {S : Set ℕ} (h : ∃ n, n ∈ S) {n : ℕ} (hn : n ∈ S) :
    minOfNatSet S ≤ (n : WithTop ℕ) := by
  classical
  unfold minOfNatSet
  rw [dif_pos h]
  exact_mod_cast Nat.find_min' h hn

theorem minOfNatSet_exists_mem (S : Set ℕ) (h : ∃ n, n ∈ S) :
    ∃ n, n ∈ S ∧ minOfNatSet S = (n : WithTop ℕ) := by
  classical
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  simp [minOfNatSet, h]

theorem qMin_eq_top_iff {n p r0 : ℕ} (D : SystemData n p r0) :
    qMin D = ⊤ ↔ ¬ ∃ q, Feasible D q := by
  classical
  simpa [qMin, feasibleRowCounts] using minOfNatSet_eq_top_iff (feasibleRowCounts D)

theorem qMin_le_of_feasible {n p r0 : ℕ} (D : SystemData n p r0) {q : ℕ}
    (h : Feasible D q) : qMin D ≤ (q : WithTop ℕ) := by
  classical
  unfold qMin
  exact minOfNatSet_le ⟨q, h⟩ h

/-- 存在可行行数时的第一个可行行数。 -/
noncomputable def firstFeasible {n p r0 : ℕ} (D : SystemData n p r0)
    (h : ∃ q, Feasible D q) : ℕ := by
  classical
  exact Nat.find h

theorem qMin_eq_find {n p r0 : ℕ} (D : SystemData n p r0)
    (h : ∃ q, Feasible D q) :
    qMin D = (firstFeasible D h : WithTop ℕ) := by
  classical
  simp [qMin, minOfNatSet, feasibleRowCounts, h, firstFeasible]

theorem feasible_firstFeasible {n p r0 : ℕ} (D : SystemData n p r0)
    (h : ∃ q, Feasible D q) : Feasible D (firstFeasible D h) := by
  classical
  exact Nat.find_spec h

/-- 行堆叠的秩不超过两块秩之和。 -/
theorem rank_fromRows_le {K : Type*} [Field K] {m m' n : Type*}
    [Fintype m] [Fintype m'] [Fintype n]
    (M : Matrix m n K) (N : Matrix m' n K) :
    (Matrix.fromRows M N).rank ≤ M.rank + N.rank := by
  rw [rank_eq_finrank_rowSpace, rank_eq_finrank_rowSpace, rank_eq_finrank_rowSpace,
    rowSpace_fromRows]
  have h := Submodule.finrank_sup_add_finrank_inf_eq (rowSpace M) (rowSpace N)
  have hinf : Module.finrank K ↥(rowSpace M ⊓ rowSpace N) ≤
      Module.finrank K ↥(rowSpace N) := Submodule.finrank_mono inf_le_right
  omega

/-- 在左侧补零行不改变秩。 -/
theorem rank_fromRows_zero_left {K : Type*} [Field K] {m n : Type*}
    [Fintype m] [Fintype n] (M : Matrix m n K) :
    (Matrix.fromRows (0 : Matrix (Fin 0) n K) M).rank = M.rank := by
  rw [rank_eq_finrank_rowSpace, rank_eq_finrank_rowSpace, rowSpace_fromRows,
    rowSpace_zero, bot_sup_eq]

theorem rowSpace_one_eq_top {n : ℕ} :
    rowSpace (1 : Matrix (Fin n) (Fin n) ℝ) = ⊤ := by
  apply Submodule.eq_of_le_of_finrank_eq le_top
  rw [← rank_eq_finrank_rowSpace, Matrix.rank_one, finrank_top]
  simp

end Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel
