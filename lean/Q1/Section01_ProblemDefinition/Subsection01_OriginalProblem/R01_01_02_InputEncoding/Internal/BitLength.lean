import Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.R01_01_02_InputEncoding.Definitions

/-!
`Q1/Section01_ProblemDefinition/Subsection01_OriginalProblem/R01_01_02_InputEncoding/Internal/BitLength.lean`

01.01.02 的位长辅助引理：整数位长的运算界，以及有理矩阵在行重排、
行堆叠下的位长公式。这里只使用已定义的 `bitsInt`、`bitsRat`、`bitsMatrix`，
不引入新的编码约定。
-/

namespace Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.InputEncoding

open Matrix
open scoped BigOperators

theorem bitsInt_zero : bitsInt 0 = 0 := by
  simp [bitsInt]

theorem bitsInt_eq_zero {z : ℤ} : bitsInt z = 0 ↔ z = 0 := by
  unfold bitsInt
  rw [Nat.size_eq_zero, Int.natAbs_eq_zero]

theorem bitsInt_pos {z : ℤ} (hz : z ≠ 0) : 0 < bitsInt z := by
  have hne : bitsInt z ≠ 0 := by
    intro h
    exact hz ((bitsInt_eq_zero).mp h)
  exact Nat.pos_of_ne_zero hne

/-- 位长上界与绝对值上界的等价形式。 -/
theorem bitsInt_le_iff {z : ℤ} {L : ℕ} :
    bitsInt z ≤ L ↔ z.natAbs < 2 ^ L := by
  unfold bitsInt
  exact Nat.size_le

theorem bitsInt_le_of_natAbs_lt {z : ℤ} {L : ℕ}
    (h : z.natAbs < 2 ^ L) : bitsInt z ≤ L :=
  (bitsInt_le_iff).mpr h

theorem bitsInt_neg (z : ℤ) : bitsInt (-z) = bitsInt z := by
  simp [bitsInt]

theorem nat_size_add_le (a b : ℕ) :
    (a + b).size ≤ 1 + max a.size b.size := by
  rw [Nat.size_le]
  have ha : a < 2 ^ max a.size b.size :=
    lt_of_lt_of_le (Nat.lt_size_self a)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left a.size b.size))
  have hb : b < 2 ^ max a.size b.size :=
    lt_of_lt_of_le (Nat.lt_size_self b)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right a.size b.size))
  calc
    a + b < 2 ^ max a.size b.size + 2 ^ max a.size b.size := Nat.add_lt_add ha hb
    _ = 2 ^ (1 + max a.size b.size) := by rw [Nat.pow_add, Nat.pow_one]; ring

theorem nat_size_mul_le (a b : ℕ) :
    (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le]
  calc
    a * b < 2 ^ a.size * 2 ^ b.size :=
      Nat.mul_lt_mul_of_le_of_lt (le_of_lt (Nat.lt_size_self a))
        (Nat.lt_size_self b) (by positivity)
    _ = 2 ^ (a.size + b.size) := (Nat.pow_add 2 a.size b.size).symm

theorem bitsInt_add_le (z w : ℤ) :
    bitsInt (z + w) ≤ 1 + max (bitsInt z) (bitsInt w) := by
  have h := Int.natAbs_add_le z w
  calc
    bitsInt (z + w) = ((z + w).natAbs).size := rfl
    _ ≤ (z.natAbs + w.natAbs).size := Nat.size_le_size h
    _ ≤ 1 + max z.natAbs.size w.natAbs.size := nat_size_add_le _ _
    _ = 1 + max (bitsInt z) (bitsInt w) := rfl

theorem bitsInt_mul_le (z w : ℤ) :
    bitsInt (z * w) ≤ bitsInt z + bitsInt w := by
  rw [bitsInt, Int.natAbs_mul]
  exact nat_size_mul_le _ _

theorem bitsInt_sub_le (z w : ℤ) :
    bitsInt (z - w) ≤ 1 + max (bitsInt z) (bitsInt w) := by
  simpa [sub_eq_add_neg, bitsInt_neg] using bitsInt_add_le z (-w)

/-- 行置换不改变有理矩阵的总位长。 -/
theorem bitsMatrix_reindex {m m' n : ℕ} (e : Fin m ≃ Fin m')
    (M : Matrix (Fin m) (Fin n) ℚ) :
    bitsMatrix (M.reindex e (Equiv.refl (Fin n))) = bitsMatrix M := by
  classical
  change (∑ i : Fin m', ∑ j : Fin n,
      bitsRat ((M.reindex e (Equiv.refl (Fin n))) i j)) =
    ∑ i : Fin m, ∑ j : Fin n, bitsRat (M i j)
  exact Fintype.sum_equiv e.symm
    (fun i : Fin m' => ∑ j : Fin n,
      bitsRat ((M.reindex e (Equiv.refl (Fin n))) i j))
    (fun i : Fin m => ∑ j : Fin n, bitsRat (M i j))
    (by
      intro i
      simp [Matrix.reindex_apply, Matrix.submatrix])

/-- 两份有理矩阵按行堆叠为 `Fin (m+p)` 行后，总位长相加。 -/
theorem bitsMatrix_fromRows_fin {m p n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (B : Matrix (Fin p) (Fin n) ℚ) :
    bitsMatrix ((Matrix.reindex finSumFinEquiv (Equiv.refl (Fin n)))
        (Matrix.fromRows A B)) =
      bitsMatrix A + bitsMatrix B := by
  classical
  change (∑ i : Fin (m + p), ∑ j : Fin n,
      bitsRat (((Matrix.reindex finSumFinEquiv (Equiv.refl (Fin n)))
        (Matrix.fromRows A B)) i j)) =
    (∑ i : Fin m, ∑ j : Fin n, bitsRat (A i j)) +
      (∑ i : Fin p, ∑ j : Fin n, bitsRat (B i j))
  calc
    (∑ i : Fin (m + p), ∑ j : Fin n,
        bitsRat (((Matrix.reindex finSumFinEquiv (Equiv.refl (Fin n)))
          (Matrix.fromRows A B)) i j))
        = ∑ i : Fin m ⊕ Fin p, ∑ j : Fin n,
            bitsRat ((Matrix.fromRows A B) i j) := by
          exact Fintype.sum_equiv finSumFinEquiv.symm
            (fun i : Fin (m + p) => ∑ j : Fin n,
              bitsRat (((Matrix.reindex finSumFinEquiv (Equiv.refl (Fin n)))
                (Matrix.fromRows A B)) i j))
            (fun i : Fin m ⊕ Fin p => ∑ j : Fin n,
              bitsRat ((Matrix.fromRows A B) i j))
            (by
              intro i
              simp [Matrix.reindex_apply, Matrix.submatrix])
    _ = (∑ i : Fin m, ∑ j : Fin n, bitsRat (A i j)) +
          (∑ i : Fin p, ∑ j : Fin n, bitsRat (B i j)) := by
        rw [Fintype.sum_sum_type]
        rfl

/-- 注入行/列选择不会增加有理矩阵的总位长。 -/
theorem bitsMatrix_submatrix_le {m n m' n' : ℕ}
    (M : Matrix (Fin m) (Fin n) ℚ) (r : Fin m' → Fin m) (c : Fin n' → Fin n)
    (hr : Function.Injective r) (hc : Function.Injective c) :
    bitsMatrix (M.submatrix r c) ≤ bitsMatrix M := by
  classical
  change (∑ i' : Fin m', ∑ j' : Fin n', bitsRat (M (r i') (c j'))) ≤
    ∑ i : Fin m, ∑ j : Fin n, bitsRat (M i j)
  have hrow (i' : Fin m') :
      (∑ j' : Fin n', bitsRat (M (r i') (c j'))) =
        ∑ j ∈ Finset.univ.image c, bitsRat (M (r i') j) := by
    exact (Finset.sum_image (s := Finset.univ)
      (f := fun j : Fin n => bitsRat (M (r i') j)) (g := c)
      (by intro x _ y _ h; exact hc h)).symm
  have hcol (i' : Fin m') :
      (∑ j ∈ Finset.univ.image c, bitsRat (M (r i') j)) ≤
        ∑ j : Fin n, bitsRat (M (r i') j) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro x _
      exact Finset.mem_univ x
    · intro x _ _
      exact Nat.zero_le _
  have hrows :
      (∑ i' : Fin m', ∑ j : Fin n, bitsRat (M (r i') j)) =
        ∑ i ∈ Finset.univ.image r, ∑ j : Fin n, bitsRat (M i j) := by
    exact (Finset.sum_image (s := Finset.univ)
      (f := fun i : Fin m => ∑ j : Fin n, bitsRat (M i j)) (g := r)
      (by intro x _ y _ h; exact hr h)).symm
  have hrowsub :
      (∑ i ∈ Finset.univ.image r, ∑ j : Fin n, bitsRat (M i j)) ≤
        ∑ i : Fin m, ∑ j : Fin n, bitsRat (M i j) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro x _
      exact Finset.mem_univ x
    · intro x _ _
      exact Nat.zero_le _
  calc
    (∑ i' : Fin m', ∑ j' : Fin n', bitsRat (M (r i') (c j')))
        ≤ ∑ i' : Fin m', ∑ j : Fin n, bitsRat (M (r i') j) := by
          refine Finset.sum_le_sum ?_
          intro i' _
          exact (hrow i').le.trans (hcol i')
    _ = ∑ i ∈ Finset.univ.image r, ∑ j : Fin n, bitsRat (M i j) := hrows
    _ ≤ ∑ i : Fin m, ∑ j : Fin n, bitsRat (M i j) := hrowsub

/-- 矩阵单项的最大分量位长不超过矩阵的最大分量位长。 -/
theorem BitsRat_entry_le_BitsMatrix {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ)
    (i : Fin m) (j : Fin n) : BitsRat (M i j) ≤ BitsMatrix M := by
  unfold BitsMatrix
  exact le_trans (Finset.le_sup (f := fun j : Fin n => BitsRat (M i j))
      (Finset.mem_univ j))
    (Finset.le_sup (f := fun i : Fin m =>
      Finset.univ.sup (fun j : Fin n => BitsRat (M i j))) (Finset.mem_univ i))

/-- 子矩阵的最大分量位长不超过原矩阵。 -/
theorem BitsMatrix_submatrix_le {m n m' n' : ℕ}
    (M : Matrix (Fin m) (Fin n) ℚ) (r : Fin m' → Fin m) (c : Fin n' → Fin n) :
    BitsMatrix (M.submatrix r c) ≤ BitsMatrix M := by
  classical
  unfold BitsMatrix
  refine Finset.sup_le ?_
  intro i _
  refine Finset.sup_le ?_
  intro j _
  simpa [Matrix.submatrix_apply, BitsMatrix] using
    BitsRat_entry_le_BitsMatrix M (r i) (c j)

/-- 行重排不改变最大分量位长。 -/
theorem BitsMatrix_reindex {m m' n : ℕ} (e : Fin m ≃ Fin m')
    (M : Matrix (Fin m) (Fin n) ℚ) :
    BitsMatrix (M.reindex e (Equiv.refl (Fin n))) = BitsMatrix M := by
  have h1 : M.reindex e (Equiv.refl (Fin n)) = M.submatrix e.symm id := by
    ext i j
    simp [Matrix.reindex_apply, Matrix.submatrix]
  apply le_antisymm
  · rw [h1]
    exact BitsMatrix_submatrix_le M e.symm id
  · have h := BitsMatrix_submatrix_le
      (M.reindex e (Equiv.refl (Fin n))) e id
    have hEq : (M.reindex e (Equiv.refl (Fin n))).submatrix e id = M := by
      ext i j
      simp [Matrix.reindex_apply, Matrix.submatrix]
    rw [hEq] at h
    exact h

/-- 行堆叠的最大分量位长不超过两块中的较大者。 -/
theorem BitsMatrix_fromRows_fin_le {m p n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (B : Matrix (Fin p) (Fin n) ℚ) :
    BitsMatrix ((Matrix.reindex finSumFinEquiv (Equiv.refl (Fin n)))
        (Matrix.fromRows A B)) ≤
      max (BitsMatrix A) (BitsMatrix B) := by
  classical
  unfold BitsMatrix
  refine Finset.sup_le ?_
  intro i _
  refine Finset.sup_le ?_
  intro j _
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases h : finSumFinEquiv.symm i with a | b
  · change BitsRat (A a j) ≤ max (BitsMatrix A) (BitsMatrix B)
    exact le_trans (BitsRat_entry_le_BitsMatrix A a j) (le_max_left _ _)
  · change BitsRat (B b j) ≤ max (BitsMatrix A) (BitsMatrix B)
    exact le_trans (BitsRat_entry_le_BitsMatrix B b j) (le_max_right _ _)

end Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.InputEncoding
