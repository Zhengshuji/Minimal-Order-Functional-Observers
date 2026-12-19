import Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.R01_01_02_InputEncoding.Bounds
import Q1.Section02_EquivalentReformulation.Tools.RationalBitLenAdd

/-! 02.05.01：有理线性代数基本工具的 Section 02 接口。

当前先迁移位长定义与 `bits ≤ 2mn·Bits` 的矩阵换算；Hadamard、Bareiss 与逐工具代价仍待完成。
-/

namespace Q1.Section02_EquivalentReformulation.Subsection05_RationalComplexity.RationalTools

open Matrix
open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.InputEncoding
open Q1.Section02_EquivalentReformulation.Tools.RationalBitLen
open scoped BigOperators

/-- 02.05.01.2 的第一项：有理矩阵的 `bits` 与 `Bits` 换算。 -/
theorem bitsMatrix_le_two_mul_BitsMatrix {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℚ) :
    bitsMatrix M ≤ 2 * (m * n) * BitsMatrix M := by
  classical
  have hRat : ∀ q : ℚ, bitsRat q ≤ 2 * BitsRat q := by
    intro q
    unfold bitsRat BitsRat
    have hnum : bitsInt q.num ≤ max (bitsInt q.num) q.den.size := Nat.le_max_left _ _
    have hden : q.den.size ≤ max (bitsInt q.num) q.den.size := Nat.le_max_right _ _
    omega
  have hEntry : ∀ i j, bitsRat (M i j) ≤ 2 * BitsMatrix M := by
    intro i j
    have h1 : BitsRat (M i j) ≤ BitsMatrix M := by
      unfold BitsMatrix
      exact le_trans (Finset.le_sup (f := fun j : Fin n => BitsRat (M i j))
        (Finset.mem_univ j))
        (Finset.le_sup (f := fun i : Fin m =>
          Finset.univ.sup (fun j : Fin n => BitsRat (M i j))) (Finset.mem_univ i))
    exact (hRat (M i j)).trans (Nat.mul_le_mul_left 2 h1)
  unfold bitsMatrix
  calc
    (∑ i : Fin m, ∑ j : Fin n, bitsRat (M i j))
        ≤ ∑ i : Fin m, ∑ j : Fin n, 2 * BitsMatrix M := by
          refine Finset.sum_le_sum ?_
          intro i _
          refine Finset.sum_le_sum ?_
          intro j _
          exact hEntry i j
    _ = 2 * (m * n) * BitsMatrix M := by
      simp [Finset.sum_const, mul_assoc, mul_comm, mul_left_comm]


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

lemma BitsMatrix_mul_le {m t n : ℕ} (X : Matrix (Fin m) (Fin t) ℚ)
    (Y : Matrix (Fin t) (Fin n) ℚ) :
    BitsMatrix (X * Y) ≤ (t + 1) * (BitsMatrix X + BitsMatrix Y + 1) := by
  classical
  unfold BitsMatrix
  refine Finset.sup_le ?_
  intro i _
  refine Finset.sup_le ?_
  intro j _
  have hXY : (X * Y) i j = ∑ k : Fin t, X i k * Y k j := by
    rw [Matrix.mul_apply]
  rw [hXY]
  have hsum := BitsRat_sum_le (Finset.univ) (fun k : Fin t => X i k * Y k j)
    (BitsMatrix X + BitsMatrix Y) (by
      intro k _
      exact (BitsRat_mul_le _ _).trans
        (Nat.add_le_add (BitsRat_entry_le_BitsMatrix X i k)
          (BitsRat_entry_le_BitsMatrix Y k j)))
  simpa [BitsMatrix] using hsum

lemma BitsMatrix_add_le {m n : ℕ} (X Y : Matrix (Fin m) (Fin n) ℚ) :
    BitsMatrix (X + Y) ≤ 1 + BitsMatrix X + BitsMatrix Y := by
  classical
  unfold BitsMatrix
  refine Finset.sup_le ?_
  intro i _
  refine Finset.sup_le ?_
  intro j _
  have h := BitsRat_add_le (X i j) (Y i j)
  rw [Matrix.add_apply]
  refine h.trans ?_
  have hx := BitsRat_entry_le_BitsMatrix X i j
  have hy := BitsRat_entry_le_BitsMatrix Y i j
  have h' : 1 + BitsRat (X i j) + BitsRat (Y i j) ≤
      1 + BitsMatrix X + BitsMatrix Y := by omega
  simpa [BitsMatrix] using h'

lemma bitsMatrix_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ) :
    bitsMatrix Mᵀ = bitsMatrix M := by
  unfold bitsMatrix
  conv_lhs => rw [Finset.sum_comm]
  simp [Matrix.transpose_apply]

lemma BitsMatrix_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ) :
    BitsMatrix Mᵀ = BitsMatrix M := by
  apply le_antisymm
  · unfold BitsMatrix
    refine Finset.sup_le ?_
    intro i _
    refine Finset.sup_le ?_
    intro j _
    simpa [Matrix.transpose_apply, BitsMatrix] using BitsRat_entry_le_BitsMatrix M j i
  · unfold BitsMatrix
    refine Finset.sup_le ?_
    intro i _
    refine Finset.sup_le ?_
    intro j _
    simpa [Matrix.transpose_apply, BitsMatrix] using BitsRat_entry_le_BitsMatrix Mᵀ j i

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

lemma BitsMatrix_fromRows_fin_le {m p n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (B : Matrix (Fin p) (Fin n) ℚ) :
    BitsMatrix ((Matrix.reindex finSumFinEquiv (Equiv.refl (Fin n))) (Matrix.fromRows A B)) ≤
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

lemma BitsMatrix_fromCols_fin_le {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (B : Matrix (Fin m) (Fin p) ℚ) :
    BitsMatrix ((Matrix.reindex (Equiv.refl (Fin m)) finSumFinEquiv) (Matrix.fromCols A B)) ≤
      max (BitsMatrix A) (BitsMatrix B) := by
  classical
  unfold BitsMatrix
  refine Finset.sup_le ?_
  intro i _
  refine Finset.sup_le ?_
  intro j _
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases h : finSumFinEquiv.symm j with a | b
  · change BitsRat (A i a) ≤ max (BitsMatrix A) (BitsMatrix B)
    exact le_trans (BitsRat_entry_le_BitsMatrix A i a) (le_max_left _ _)
  · change BitsRat (B i b) ≤ max (BitsMatrix A) (BitsMatrix B)
    exact le_trans (BitsRat_entry_le_BitsMatrix B i b) (le_max_right _ _)

noncomputable def rowDen {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ) (i : Fin m) : ℕ :=
  Finset.univ.lcm (fun j : Fin n => (M i j).den)

noncomputable def rowClear {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ) :
    Matrix (Fin m) (Fin n) ℤ :=
  fun i j => (M i j).num * ((rowDen M i / (M i j).den : ℕ) : ℤ)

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

lemma BitsMatrixInt_rowClear_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ) :
    BitsMatrixInt (rowClear M) ≤ (n + 1) * BitsMatrix M := by
  classical
  by_cases hn : n = 0
  · subst n
    simp [BitsMatrixInt, rowClear, BitsInt]
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    unfold BitsMatrixInt
    refine Finset.sup_le ?_
    intro i _
    refine Finset.sup_le ?_
    intro j _
    show (rowClear M i j).natAbs.size ≤ (n + 1) * BitsMatrix M
    unfold rowClear
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    have hnum : (M i j).num.natAbs.size ≤ BitsMatrix M := by
      have h := BitsRat_entry_le_BitsMatrix M i j
      exact (le_max_left _ _).trans h
    have hdvd : (M i j).den ∣ rowDen M i := rowDen_dvd M i j
    have hquot : (rowDen M i / (M i j).den) ∣ rowDen M i :=
      ⟨(M i j).den, by simpa [mul_comm] using (Nat.div_mul_cancel hdvd).symm⟩
    have hquotSize : (rowDen M i / (M i j).den).size ≤ (rowDen M i).size :=
      nat_size_le_size_of_dvd (rowDen_pos M i hpos) hquot
    have hrowSize : (rowDen M i).size ≤ n * BitsMatrix M := rowDen_size_le M i hpos
    calc
      ((M i j).num.natAbs * (rowDen M i / (M i j).den)).size
          ≤ (M i j).num.natAbs.size + (rowDen M i / (M i j).den).size :=
            nat_size_mul_le _ _
      _ ≤ BitsMatrix M + n * BitsMatrix M :=
            Nat.add_le_add hnum (hquotSize.trans hrowSize)
      _ = (n + 1) * BitsMatrix M := by ring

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

lemma hadamard_det_bound {s : ℕ} (D : Matrix (Fin s) (Fin s) ℤ) {B : ℕ}
    (hB : ∀ i j, |D i j| ≤ (B : ℤ)) :
    |(D.det : ℝ)| ≤ (Real.sqrt (s : ℝ)) ^ s * (B : ℝ) ^ s := by
  classical
  let A : Matrix (Fin s) (Fin s) ℝ := D.map (Int.castRingHom ℝ)
  have hAdet : A.det = (D.det : ℝ) := by
    simpa [A] using (RingHom.map_det (Int.castRingHom ℝ) D).symm
  let E := EuclideanSpace ℝ (Fin s)
  have hfin : Module.finrank ℝ E = s := by simp [E]
  letI : Fact (Module.finrank ℝ E = s) := ⟨hfin⟩
  let e : OrthonormalBasis (Fin s) ℝ E := EuclideanSpace.basisFun (Fin s) ℝ
  let f : Fin s → E := fun j => WithLp.toLp 2 (fun i : Fin s => A i j)
  have hmat : e.toBasis.toMatrix f = A := by
    ext i j
    rw [Module.Basis.toMatrix_apply]
    simp [e, f, A, EuclideanSpace.basisFun_repr, E]
  let o : Orientation ℝ E (Fin s) := e.toBasis.orientation
  have hvol : o.volumeForm = e.toBasis.det := by
    exact Orientation.volumeForm_robust o e rfl
  have hBreal : ∀ i j, |A i j| ≤ (B : ℝ) := by
    intro i j
    have h : |D i j| ≤ (B : ℤ) := hB i j
    have h' : (|D i j| : ℝ) ≤ (B : ℝ) := by exact_mod_cast h
    simpa [A] using h'
  have hnorm : ∀ j, ‖f j‖ ≤ Real.sqrt (s : ℝ) * (B : ℝ) := by
    intro j
    rw [EuclideanSpace.norm_eq]
    have hsum : (∑ i : Fin s, ‖(f j).ofLp i‖ ^ 2) ≤ (s : ℝ) * (B : ℝ) ^ 2 := by
      calc
        (∑ i : Fin s, ‖(f j).ofLp i‖ ^ 2)
            ≤ ∑ i : Fin s, (B : ℝ) ^ 2 := by
              refine Finset.sum_le_sum ?_
              intro i _
              simp only [f, WithLp.ofLp_toLp, Real.norm_eq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hBreal i j) 2
        _ = (s : ℝ) * (B : ℝ) ^ 2 := by simp
    calc
      Real.sqrt (∑ i : Fin s, ‖(f j).ofLp i‖ ^ 2)
          ≤ Real.sqrt ((s : ℝ) * (B : ℝ) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt (s : ℝ) * (B : ℝ) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg s), Real.sqrt_sq (Nat.cast_nonneg B)]
  have hprod :
      (∏ j : Fin s, ‖f j‖) ≤ ∏ _j : Fin s, (Real.sqrt (s : ℝ) * (B : ℝ)) := by
    exact prod_le_prod_of_nonneg (Finset.univ : Finset (Fin s))
      (fun j _ => norm_nonneg _) (fun _ _ => by positivity) (fun j _ => hnorm j)
  calc
    |(D.det : ℝ)| = |A.det| := by rw [hAdet]
    _ = |o.volumeForm f| := by
      rw [hvol, Module.Basis.det_apply, hmat]
    _ ≤ ∏ j : Fin s, ‖f j‖ := Orientation.abs_volumeForm_apply_le o f
    _ ≤ ∏ _j : Fin s, (Real.sqrt (s : ℝ) * (B : ℝ)) := hprod
    _ = (Real.sqrt (s : ℝ)) ^ s * (B : ℝ) ^ s := by
      simp [Finset.prod_const, mul_pow]

end Q1.Section02_EquivalentReformulation.Subsection05_RationalComplexity.RationalTools
