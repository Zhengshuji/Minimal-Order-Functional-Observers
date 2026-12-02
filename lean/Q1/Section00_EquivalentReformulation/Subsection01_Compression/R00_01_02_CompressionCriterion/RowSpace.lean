import Mathlib

/-!
`Q1/Section00_EquivalentReformulation/Subsection01_Compression/R00_01_02_CompressionCriterion/RowSpace.lean`

行空间工具：`rank [A; B] = rank B ↔ row A ⊆ row B`，以及行堆叠交换不改变秩。
00.01.02 的 (5a) 与因子化都用它。
-/

namespace Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion

open Module

variable {K : Type*} [Field K]
variable {m n m₁ m₂ : Type*}

section Dim

variable {E : Type*} [AddCommGroup E] [Module K E] [FiniteDimensional K E]

/-- `finrank (S ⊔ T) = finrank S` 当且仅当 `T ≤ S`；用来把秩等式变成行空间包含。 -/
theorem finrank_sup_eq_iff_le (S T : Submodule K E) :
    finrank K ↥(S ⊔ T) = finrank K ↥S ↔ T ≤ S := by
  constructor
  · intro h
    have hdim : finrank K ↥(S ⊔ T) + finrank K ↥(S ⊓ T) =
        finrank K ↥S + finrank K ↥T :=
      Submodule.finrank_sup_add_finrank_inf_eq S T
    have hinf : finrank K ↥(S ⊓ T) ≤ finrank K ↥T := Submodule.finrank_mono inf_le_right
    have hTeq : finrank K ↥T = finrank K ↥(S ⊓ T) := by omega
    have hST : S ⊓ T = T := Submodule.eq_of_le_of_finrank_eq inf_le_right hTeq.symm
    rw [← hST]
    exact inf_le_left
  · intro h
    exact congrArg (fun X : Submodule K E => finrank K ↥X) (sup_eq_left.mpr h)

end Dim

/-- 行空间：矩阵各行张成的子空间。 -/
def rowSpace (M : Matrix m n K) : Submodule K (n → K) :=
  Submodule.span K (Set.range (fun i : m => M i))

/-- 行空间是转置列空间。 -/
theorem rowSpace_eq_span_col_transpose (M : Matrix m n K) :
    rowSpace M = Submodule.span K (Set.range M.transpose.col) := by
  rw [rowSpace]
  rfl

/-- 行堆叠的行空间是两个行空间的上确界。 -/
theorem rowSpace_fromRows (A : Matrix m₁ n K) (B : Matrix m₂ n K) :
    rowSpace (Matrix.fromRows A B) = rowSpace A ⊔ rowSpace B := by
  have hset : Set.range (fun i : m₁ ⊕ m₂ => Matrix.fromRows A B i) =
      Set.range A ∪ Set.range B := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      cases i with
      | inl i => exact Or.inl ⟨i, rfl⟩
      | inr j => exact Or.inr ⟨j, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr j, rfl⟩
  rw [rowSpace, rowSpace, rowSpace, hset, Submodule.span_union]

section Rank

variable [Fintype m] [Fintype n]

/-- 秩等于行空间维数。 -/
theorem rank_eq_finrank_rowSpace (M : Matrix m n K) :
    Matrix.rank M = finrank K ↥(rowSpace M) := by
  rw [rowSpace_eq_span_col_transpose, ← Matrix.rank_eq_finrank_span_cols M.transpose]
  exact (Matrix.rank_transpose M).symm

end Rank

section RankFromRows

variable [Fintype n] [Fintype m₁] [Fintype m₂]

/-- (5a) 的包含形式：`rank [A; B] = rank B ↔ row A ≤ row B`。 -/
theorem rank_fromRows_eq_rank_iff (A : Matrix m₁ n K) (B : Matrix m₂ n K) :
    Matrix.rank (Matrix.fromRows A B) = Matrix.rank B ↔ rowSpace A ≤ rowSpace B := by
  rw [rank_eq_finrank_rowSpace, rank_eq_finrank_rowSpace, rowSpace_fromRows,
    sup_comm (rowSpace A) (rowSpace B)]
  exact finrank_sup_eq_iff_le (rowSpace B) (rowSpace A)

end RankFromRows

section Comm

variable [Fintype m] [Fintype m'] [Fintype n]

/-- 行堆叠的次序不影响秩。 -/
theorem rank_fromRows_comm (A : Matrix m n K) (B : Matrix m' n K) :
    (Matrix.fromRows A B).rank = (Matrix.fromRows B A).rank := by
  rw [rank_eq_finrank_rowSpace, rank_eq_finrank_rowSpace, rowSpace_fromRows,
    rowSpace_fromRows, sup_comm]

end Comm

section VecMul

variable [Fintype m]

/-- 每一行都在行映射的像里。 -/
theorem rowSpace_le_range [DecidableEq m] (M : Matrix m n K) :
    rowSpace M ≤ LinearMap.range (Matrix.vecMulLinear M) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  refine ⟨Pi.single i 1, ?_⟩
  funext j
  simp [Matrix.vecMulLinear]

/-- 行映射的像在行空间里。 -/
theorem range_le_rowSpace (M : Matrix m n K) :
    LinearMap.range (Matrix.vecMulLinear M) ≤ rowSpace M := by
  rintro _ ⟨u, rfl⟩
  have h : Matrix.vecMulLinear M u = ∑ i, u i • M i := by
    ext j
    simp only [Matrix.vecMulLinear, Finset.sum_apply]
    exact Finset.sum_congr rfl fun x _ => by simp [Pi.smul_apply, smul_eq_mul]
  rw [h]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- 行空间等于行映射的像。 -/
theorem range_eq_rowSpace [DecidableEq m] (M : Matrix m n K) :
    LinearMap.range (Matrix.vecMulLinear M) = rowSpace M :=
  le_antisymm (range_le_rowSpace M) (rowSpace_le_range M)

/-- 行空间中的每个向量都是某个自由行的像。 -/
theorem mem_rowSpace_iff_exists_vecMul [DecidableEq m] (M : Matrix m n K) (w : n → K) :
    w ∈ rowSpace M ↔ ∃ u : m → K, Matrix.vecMul u M = w := by
  rw [← range_eq_rowSpace M]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u, hu⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u, rfl⟩

end VecMul

/-- [Lemma] 右乘 `M` 不放大行空间：`row (X M) ≤ row M`。 -/
theorem rowSpace_mul_le {p m n : Type*} [Fintype p] [Fintype m] [Fintype n]
    [DecidableEq m] (X : Matrix p m K) (M : Matrix m n K) :
    rowSpace (X * M) ≤ rowSpace M := by
  have h : ∀ i : p, Matrix.vecMulLinear M (X i) = (X * M) i := by
    intro i
    ext j
    rw [Matrix.vecMulLinear_apply, Matrix.vecMul_apply_eq_sum, Matrix.mul_apply]
  rw [rowSpace, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  show (X * M) i ∈ rowSpace M
  rw [← h i]
  exact range_le_rowSpace M ⟨X i, rfl⟩


end Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion
