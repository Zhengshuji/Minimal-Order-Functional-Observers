import Q1.Section02_EquivalentReformulation.Subsection05_RationalComplexity.R02_05_01_RationalTools.Statements
import Q1.Section02_EquivalentReformulation.Subsection05_RationalComplexity.R02_05_01_RationalTools.Internal.Auxiliary

/-! R02_05_01_RationalTools 的正文证明（Bounds）。 -/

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

example : bitsMatrix_le_two_mul_BitsMatrix_statement := @bitsMatrix_le_two_mul_BitsMatrix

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

example : BitsMatrix_mul_le_statement := @BitsMatrix_mul_le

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

example : BitsMatrix_add_le_statement := @BitsMatrix_add_le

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

example : BitsMatrix_transpose_statement := @BitsMatrix_transpose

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

example : BitsMatrix_fromRows_fin_le_statement := @BitsMatrix_fromRows_fin_le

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

example : BitsMatrix_fromCols_fin_le_statement := @BitsMatrix_fromCols_fin_le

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
            Q1.Section02_EquivalentReformulation.Tools.RationalBitLen.nat_size_mul_le _ _
      _ ≤ BitsMatrix M + n * BitsMatrix M :=
            Nat.add_le_add hnum (hquotSize.trans hrowSize)
      _ = (n + 1) * BitsMatrix M := by ring

example : BitsMatrixInt_rowClear_le_statement := @BitsMatrixInt_rowClear_le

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

example : hadamard_det_bound_statement := @hadamard_det_bound

end Q1.Section02_EquivalentReformulation.Subsection05_RationalComplexity.RationalTools
