import Q1.Section02_EquivalentReformulation.Subsection05_RationalComplexity.R02_05_01_RationalTools.Statements

/-! R02_05_01_RationalTools 的辅助引理。 -/

namespace Q1.Section02_EquivalentReformulation.Subsection05_RationalComplexity.RationalTools

open Matrix
open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.InputEncoding
open Q1.Section02_EquivalentReformulation.Tools.RationalBitLen
open scoped BigOperators
lemma BitsRat_mul_le (q1 q2 : ℚ) : BitsRat (q1 * q2) ≤ BitsRat q1 + BitsRat q2 := by
  simpa [BitsRat, bitsInt, bitLenRat, bitLenInt] using bitLenRat_mul q1 q2

lemma BitsRat_add_le (q1 q2 : ℚ) : BitsRat (q1 + q2) ≤ 1 + BitsRat q1 + BitsRat q2 := by
  simpa [BitsRat, bitsInt, bitLenRat, bitLenInt] using bitLenRat_add q1 q2

lemma BitsRat_zero : BitsRat (0 : ℚ) = 1 := by
  simpa [BitsRat, bitsInt, bitLenRat, bitLenInt] using bitLenRat_zero

lemma BitsRat_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℚ) (B : ℕ)
    (hB : ∀ i ∈ s, BitsRat (f i) ≤ B) :
    BitsRat (∑ i ∈ s, f i) ≤ (s.card + 1) * (B + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [BitsRat_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      have hfa := hB a (Finset.mem_insert_self a s)
      have hrest : ∀ i ∈ s, BitsRat (f i) ≤ B := fun i hi =>
        hB i (Finset.mem_insert_of_mem hi)
      have hrs := ih hrest
      calc
        BitsRat (f a + ∑ i ∈ s, f i)
            ≤ 1 + BitsRat (f a) + BitsRat (∑ i ∈ s, f i) := BitsRat_add_le _ _
        _ ≤ 1 + B + (s.card + 1) * (B + 1) := by omega
        _ = (s.card + 1 + 1) * (B + 1) := by ring

lemma BitsRat_entry_le_BitsMatrix {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ)
    (i : Fin m) (j : Fin n) : BitsRat (M i j) ≤ BitsMatrix M := by
  unfold BitsMatrix
  exact le_trans (Finset.le_sup (f := fun j : Fin n => BitsRat (M i j)) (Finset.mem_univ j))
    (Finset.le_sup (f := fun i : Fin m => Finset.univ.sup (fun j : Fin n => BitsRat (M i j)))
      (Finset.mem_univ i))

lemma bitsMatrix_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ) :
    bitsMatrix Mᵀ = bitsMatrix M := by
  unfold bitsMatrix
  conv_lhs => rw [Finset.sum_comm]
  simp [Matrix.transpose_apply]

lemma BitsMatrix_submatrix_le {m n m' n' : ℕ} (M : Matrix (Fin m) (Fin n) ℚ)
    (r : Fin m' → Fin m) (c : Fin n' → Fin n) :
    BitsMatrix (M.submatrix r c) ≤ BitsMatrix M := by
  classical
  unfold BitsMatrix
  refine Finset.sup_le ?_
  intro i _
  refine Finset.sup_le ?_
  intro j _
  simpa [Matrix.submatrix_apply, BitsMatrix] using
    BitsRat_entry_le_BitsMatrix M (r i) (c j)

lemma bitsMatrix_fromRows_fin {m p n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (B : Matrix (Fin p) (Fin n) ℚ) :
    bitsMatrix ((Matrix.reindex finSumFinEquiv (Equiv.refl (Fin n))) (Matrix.fromRows A B)) =
      bitsMatrix A + bitsMatrix B := by
  classical
  unfold bitsMatrix
  rw [Fintype.sum_equiv finSumFinEquiv.symm
    (fun i : Fin (m + p) => ∑ j : Fin n,
      bitsRat (((Matrix.reindex finSumFinEquiv (Equiv.refl (Fin n))) (Matrix.fromRows A B)) i j))
    (fun i : Fin m ⊕ Fin p => ∑ j : Fin n,
      bitsRat ((Matrix.fromRows A B) i j)) ?_]
  · rw [Fintype.sum_sum_type]
    change (∑ a₁ : Fin m, ∑ j : Fin n, bitsRat (A a₁ j)) +
        (∑ a₂ : Fin p, ∑ j : Fin n, bitsRat (B a₂ j)) =
      (∑ i : Fin m, ∑ j : Fin n, bitsRat (A i j)) +
        (∑ i : Fin p, ∑ j : Fin n, bitsRat (B i j))
    rfl
  · intro i
    simp [Matrix.reindex_apply, Matrix.submatrix]

lemma bitsMatrix_fromCols_fin {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (B : Matrix (Fin m) (Fin p) ℚ) :
    bitsMatrix ((Matrix.reindex (Equiv.refl (Fin m)) finSumFinEquiv) (Matrix.fromCols A B)) =
      bitsMatrix A + bitsMatrix B := by
  classical
  unfold bitsMatrix
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_equiv finSumFinEquiv.symm
    (fun j : Fin (n + p) =>
      bitsRat (((Matrix.reindex (Equiv.refl (Fin m)) finSumFinEquiv) (Matrix.fromCols A B)) i j))
    (fun j : Fin n ⊕ Fin p => bitsRat ((Matrix.fromCols A B) i j)) ?_]
  · rw [Fintype.sum_sum_type]
    change (∑ j : Fin n, bitsRat (A i j)) + (∑ j : Fin p, bitsRat (B i j)) =
      (∑ j : Fin n, bitsRat (A i j)) + (∑ j : Fin p, bitsRat (B i j))
    rfl
  · intro j
    simp [Matrix.reindex_apply, Matrix.submatrix]

lemma rowDen_dvd {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ) (i : Fin m) (j : Fin n) :
    (M i j).den ∣ rowDen M i :=
  Finset.dvd_lcm (Finset.mem_univ j)

lemma rowDen_size_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ) (i : Fin m) (hn : 0 < n) :
    (rowDen M i).size ≤ n * BitsMatrix M := by
  classical
  let d : Fin n → ℕ := fun j => (M i j).den
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hprodpos : 0 < ∏ j : Fin n, d j :=
    Finset.prod_pos (fun j _ => (M i j).den_pos)
  have hlcm : rowDen M i ∣ ∏ j : Fin n, d j := by
    refine Finset.lcm_dvd ?_
    intro j _
    exact Finset.dvd_prod_of_mem (fun j : Fin n => (M i j).den) (Finset.mem_univ j)
  have hsize1 : (rowDen M i).size ≤ (∏ j : Fin n, d j).size :=
    nat_size_le_size_of_dvd hprodpos hlcm
  have hsize2 : (∏ j : Fin n, d j).size ≤ ∑ j : Fin n, (d j).size :=
    nat_size_prod_le (Finset.univ : Finset (Fin n)) d Finset.univ_nonempty
  have hsum : (∑ j : Fin n, (d j).size) ≤ n * BitsMatrix M := by
    calc
      (∑ j : Fin n, (d j).size) ≤ ∑ j : Fin n, BitsMatrix M := by
        refine Finset.sum_le_sum ?_
        intro j _
        exact (le_max_right _ _).trans (BitsRat_entry_le_BitsMatrix M i j)
      _ = n * BitsMatrix M := by simp
  exact hsize1.trans (hsize2.trans hsum)

lemma rowDen_pos {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ) (i : Fin m) (hn : 0 < n) :
    0 < rowDen M i := by
  classical
  let d : Fin n → ℕ := fun j => (M i j).den
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hprodpos : 0 < ∏ j : Fin n, d j :=
    Finset.prod_pos (fun j _ => (M i j).den_pos)
  have hlcm : rowDen M i ∣ ∏ j : Fin n, d j := by
    refine Finset.lcm_dvd ?_
    intro j _
    exact Finset.dvd_prod_of_mem (fun j : Fin n => (M i j).den) (Finset.mem_univ j)
  exact Nat.pos_of_dvd_of_pos hlcm hprodpos

lemma rowClear_eq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ) (i : Fin m) (j : Fin n) :
    ((rowClear M i j : ℤ) : ℚ) = M i j * (rowDen M i : ℚ) := by
  classical
  have hdvd : (M i j).den ∣ rowDen M i := rowDen_dvd M i j
  have hrowNat : rowDen M i =
      (rowDen M i / (M i j).den) * (M i j).den := by
    simpa [mul_comm] using (Nat.div_mul_cancel hdvd).symm
  have hrow : (rowDen M i : ℚ) =
      ((rowDen M i / (M i j).den : ℕ) : ℚ) * ((M i j).den : ℚ) := by
    exact_mod_cast hrowNat
  have hnum : M i j * ((M i j).den : ℚ) = ((M i j).num : ℚ) :=
    Rat.mul_den_eq_num (M i j)
  unfold rowClear
  rw [Int.cast_mul, Int.cast_natCast, hrow]
  rw [← hnum]
  ring

lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i)
    (hle : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa := hf a (Finset.mem_insert_self a s)
      have hga := hg a (Finset.mem_insert_self a s)
      have hsf : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hsg : ∀ i ∈ s, 0 ≤ g i := fun i hi => hg i (Finset.mem_insert_of_mem hi)
      have hle_s : ∀ i ∈ s, f i ≤ g i := fun i hi => hle i (Finset.mem_insert_of_mem hi)
      have hprod_f : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hsf
      exact mul_le_mul (hle a (Finset.mem_insert_self a s)) (ih hsf hsg hle_s) hprod_f hga

end Q1.Section02_EquivalentReformulation.Subsection05_RationalComplexity.RationalTools
