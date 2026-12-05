import Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.R03_01_01_CoefficientSize.ExplicitChartBounds
import Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.R03_01_01_CoefficientSize.InputDerivedBitLength

namespace Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.CoefficientSize

open scoped Matrix

open Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.RationalBasis

/-- Passing from an integer representation with a shared denominator to the
canonical representation can only decrease the denominator and numerators. -/
theorem bitLenMat_le_of_shared_rep {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℚ)
    (z : Matrix (Fin m) (Fin k) ℤ) {d B : ℕ} (hd : 0 < d)
    (he : ∀ i j, M i j = (z i j : ℚ) / d)
    (hden : d.size ≤ B) (hz : ∀ i j, bitLenInt (z i j) ≤ B) :
    bitLenMat M ≤ B := by
  have hdvd : M.den ∣ d := mat_den_dvd_of_entry M (by
    intro i j
    rw [he]
    exact_mod_cast rat_div_den_dvd_int (z i j) (d : ℤ) (by exact_mod_cast hd.ne'))
  obtain ⟨v, hv⟩ := hdvd
  have hvp : 0 < v := by
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at hv
    omega
  have hfactor (i : Fin m) (j : Fin k) : z i j = M.num i j * (v : ℤ) := by
    have hh := he i j
    rw [← Matrix.num_div_den M i j, hv, Nat.cast_mul] at hh
    have h1 : (M.den : ℚ) ≠ 0 := by exact_mod_cast (mat_den_pos M).ne'
    have h2 : (v : ℚ) ≠ 0 := by exact_mod_cast hvp.ne'
    field_simp at hh
    exact_mod_cast hh.symm
  unfold bitLenMat
  refine max_le ((Nat.size_le_size (Nat.le_of_dvd hd ⟨v, hv⟩)).trans hden) (Finset.sup_le ?_)
  rintro ⟨i,j⟩ _
  refine (Nat.size_le_size ?_).trans (hz i j)
  rw [hfactor, Int.natAbs_mul]
  exact Nat.le_mul_of_pos_right _ (by simpa using hvp)

/-- The actual horizontal pair, with a flat column index. -/
def compressedPairMatrix {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (N : Matrix (Fin n) (Fin k) ℚ) : Matrix (Fin n) (Fin (k+k)) ℚ :=
  fun i j => Fin.addCases (N i) ((A*N) i) j

/-- Both blocks of the actual horizontal pair use the same denominator. -/
theorem compressedPairMatrix_bitLen_le_add {n k a b : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (N : Matrix (Fin n) (Fin k) ℚ) (hA : bitLenMat A ≤ a) (hN : bitLenMat N ≤ b) :
    bitLenMat (compressedPairMatrix A N) ≤ a + b + n.size := by
  let z : Matrix (Fin n) (Fin (k+k)) ℤ := fun i j =>
    Fin.addCases (fun l => (A.den : ℤ) * N.num i l)
      (fun l => (A.num * N.num) i l) j
  have ha := (le_max_left A.den.size _).trans hA
  have hb := (le_max_left N.den.size _).trans hN
  refine bitLenMat_le_of_shared_rep _ z (Nat.mul_pos (mat_den_pos A) (mat_den_pos N)) ?_ ?_ ?_
  · intro i j
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · simp only [compressedPairMatrix, z, Fin.addCases_left, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
      rw [← Matrix.num_div_den N i l]
      have hnz : (N.den : ℚ) ≠ 0 := by exact_mod_cast (mat_den_pos N).ne'
      have haz : (A.den : ℚ) ≠ 0 := by exact_mod_cast (mat_den_pos A).ne'
      field_simp
    · simp only [compressedPairMatrix, z, Fin.addCases_right, Nat.cast_mul]
      rw [mat_mul_entry_eq_sum_div, Matrix.mul_apply]
      push_cast
      rfl
  · have hs' : (A.den * N.den).size ≤ a + b := by
      have h := bitLenInt_mul_le
        (show bitLenInt (A.den : ℤ) ≤ a by simpa [bitLenInt] using ha)
        (show bitLenInt (N.den : ℤ) ≤ b by simpa [bitLenInt] using hb)
      simpa [bitLenInt, Int.natAbs_mul] using h
    exact hs'.trans (Nat.le_add_right _ _)
  · intro i j
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · simp only [z, Fin.addCases_left]
      have hz := bitLenInt_mul_le (show bitLenInt (A.den : ℤ) ≤ a by simpa [bitLenInt] using ha)
        ((mat_bitLenInt_num_le_bitLenMat N i l).trans hN)
      exact hz.trans (Nat.le_add_right _ _)
    · simp only [z, Fin.addCases_right]
      have hz := bitLenInt_mat_mul_entry_le A.num N.num _ _
        (fun i j => (mat_bitLenInt_num_le_bitLenMat A i j).trans hA)
        (fun i j => (mat_bitLenInt_num_le_bitLenMat N i j).trans hN) i l
      exact hz

theorem compressedPairMatrix_bitLen_le {n k L : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (N : Matrix (Fin n) (Fin k) ℚ) (hA : bitLenMat A ≤ L)
    (hN : bitLenMat N ≤ 16 * n^2 * L) (hn : 1 ≤ n) (hnL : n ≤ L) :
    bitLenMat (compressedPairMatrix A N) ≤ 18 * n^2 * L := by
  have hs := (nat_size_le_self n).trans hnL
  have hunit : L ≤ n^2 * L := by
    simpa using Nat.mul_le_mul_right L (one_le_pow_nat hn 2)
  exact (compressedPairMatrix_bitLen_le_add A N hA hN).trans (by nlinarith)

/-- The actual rectangular compression gives an annihilator with the stated
112 bound, using one common denominator for the two blocks. -/
theorem compressedPairMatrix_annihilator_bound {n k L : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (N : Matrix (Fin n) (Fin k) ℚ) (hA : bitLenMat A ≤ L)
    (hN : bitLenMat N ≤ 16 * n^2 * L) (hk : k ≤ n)
    (hn : 1 ≤ n) (hnL : n ≤ L) (hL : 4 ≤ L) :
    let M := compressedPairMatrix A N
    ∃ D : Matrix (Fin (k+k-M.rank)) (Fin (k+k)) ℚ,
      LinearMap.ker D.mulVecLin = rowSpace M ∧ bitLenMat D ≤ 112 * n^4 * L := by
  let M := compressedPairMatrix A N
  obtain ⟨D, hker, _, hD⟩ := exists_annihilator_bounded M
    (compressedPairMatrix_bitLen_le A N hA hN hn hnL)
  refine ⟨D, hker, hD.trans ?_⟩
  have hr : M.rank ≤ n := by simpa using Matrix.rank_le_card_height M
  have hsize := size_succ_le_of_le hr hnL hL
  unfold tauM
  have hb : (k+k+1) * (18*n^2*L) + (M.rank+1).size + 1 ≤
      36*n^3*L + 18*n^2*L + L + 1 := by
    have hmul := Nat.mul_le_mul_right (18*n^2*L) (show k+k+1 ≤ 2*n+1 by omega)
    nlinarith
  have hp := Nat.mul_le_mul (show 2*M.rank ≤ 2*n by omega) hb
  have hf := tauM_poly hn hL
  omega

/-- In the input theorem the transposed pair is precisely [C; CA]. -/
theorem compressedPairMatrix_transpose_eq_vcat {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℚ) (C : Matrix (Fin p) (Fin n) ℚ) :
    (compressedPairMatrix Aᵀ Cᵀ)ᵀ = vcat C (C*A) := by
  ext i j
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · simp only [compressedPairMatrix, vcat, Matrix.transpose_apply, Fin.addCases_left]
    exact (congrFun (Fin.append_left C (C*A) l) j).symm
  · simp only [compressedPairMatrix, vcat, Matrix.transpose_apply, Fin.addCases_right]
    rw [← Matrix.transpose_mul, Matrix.transpose_apply]
    exact (congrFun (Fin.append_right C (C*A) l) j).symm

/-- Input-to-annihilator construction. Transposed horizontal compression
gives the vertical stack of C and CA with a single shared denominator. -/
theorem input_compressedPair_annihilator_bound {n p L : ℕ}
    (A : Matrix (Fin n) (Fin n) ℚ) (C : Matrix (Fin p) (Fin n) ℚ)
    (hA : bitLenMat A ≤ L) (hC : bitLenMat C ≤ L)
    (hn : 1 ≤ n) (hnL : n ≤ L) (hL : 4 ≤ L) :
    let U := (compressedPairMatrix Aᵀ Cᵀ)ᵀ
    ∃ (N : Matrix (Fin n) (Fin (n-U.rank)) ℚ)
      (D : Matrix (Fin ((n-U.rank)+(n-U.rank)-(compressedPairMatrix A N).rank))
        (Fin ((n-U.rank)+(n-U.rank))) ℚ),
      U * N = 0 ∧ N.rank = n-U.rank ∧
      LinearMap.ker D.mulVecLin = rowSpace (compressedPairMatrix A N) ∧
      bitLenMat D ≤ 112*n^4*L := by
  let U := (compressedPairMatrix Aᵀ Cᵀ)ᵀ
  have hU : bitLenMat U ≤ 3*L := by
    dsimp [U]
    rw [bitLenMat_transpose]
    have h := compressedPairMatrix_bitLen_le_add Aᵀ Cᵀ
      (by rw [bitLenMat_transpose]) (by rw [bitLenMat_transpose])
    have hs := (nat_size_le_self n).trans hnL
    exact h.trans (by omega)
  obtain ⟨N, hzero, hfull, _, hN⟩ := exists_kernel_basis_bounded U hU
  have hbound := tauM_le_sixteen (tau := 3*L) U le_rfl hn hnL hL
  obtain ⟨D, hker, hD⟩ := compressedPairMatrix_annihilator_bound A N hA
    (hN.trans hbound) (Nat.sub_le _ _) hn hnL hL
  exact ⟨N, D, hzero, hfull, hker, hD⟩

/-- Gram sums with a common denominator use its square, independently of
the number of products being added. -/
theorem rational_gram_sum_bitLen_le {ι : Type*} (s : Finset ι) (a b : ι → ℤ)
    {D B : ℕ} (hd : 0 < D)
    (ha : ∀ i ∈ s, bitLenInt (a i) ≤ B) (hb : ∀ i ∈ s, bitLenInt (b i) ≤ B) :
    bitLenRat (∑ i ∈ s, ((a i : ℚ) / D) * ((b i : ℚ) / D)) ≤
      max (2*B+s.card.size) (D*D).size := by
  simp_rw [div_mul_div_comm]
  simpa only [Nat.cast_mul, Int.cast_mul, two_mul] using
    bitLenRat_sum_div_natCast_le s (fun i => a i*b i) (Nat.mul_pos hd hd)
      (fun i hi => bitLenInt_mul_le (ha i hi) (hb i hi))

/-- The full window entry. In particular, the coefficient of degree ω of
a maximal minor is included when the shift puts it in the window. -/
noncomputable def fullMinorWindow {K ι : Type*} [CommRing K] {q ω : ℕ}
    (P : Matrix (Fin q) (Fin ω) (Polynomial K)) (rows : ι → Fin ω → Fin q) :
    Matrix (ι × Fin ω) (Fin (2*ω)) K :=
  fun p t => if p.2.val ≤ t.val then ((P.submatrix (rows p.1) id).det).coeff
    (t.val - p.2.val) else 0

/-- A rational window Gram entry uses one denominator for its entire sum,
including when the family enumerates all maximal minors. -/
theorem rational_fullMinorWindow_gram_bitLen_le {ι : Type*} [Fintype ι] {q ω B : ℕ}
    (X G : Matrix (Fin q) (Fin ω) ℚ) (rows : ι → Fin ω → Fin q)
    (hB : ∀ i t, bitLenInt (((clearedPencil X G).submatrix (rows i) id).det.coeff t) ≤ B)
    (u v : Fin (2*ω)) :
    let Z := fullMinorWindow (ratPencil X G) rows
    let d := (X.den * G.den)^ω
    bitLenRat ((Zᵀ * Z) u v) ≤ max (2*B+(Fintype.card ι * ω).size) (d*d).size := by
  classical
  let d := (X.den * G.den)^ω
  let Z := fullMinorWindow (ratPencil X G) rows
  let W := fullMinorWindow (clearedPencil X G) rows
  have hd : 0 < d := pow_pos (Nat.mul_pos (mat_den_pos X) (mat_den_pos G)) _
  have he (p : ι × Fin ω) (t : Fin (2*ω)) : Z p t = (W p t : ℚ) / d := by
    by_cases ht : p.2.val ≤ t.val
    · simp only [Z, W, fullMinorWindow, ite_eq_left ht]
      exact ratPencil_minor_coeff_eq_div X G (rows p.1) id (t.val-p.2.val)
    · simp [Z, W, fullMinorWindow, ht]
  have hw (p : ι × Fin ω) (t : Fin (2*ω)) : bitLenInt (W p t) ≤ B := by
    by_cases ht : p.2.val ≤ t.val
    · simpa only [W, fullMinorWindow, ite_eq_left ht] using hB p.1 (t.val-p.2.val)
    · simp [W, fullMinorWindow, ht, bitLenInt_zero]
  change bitLenRat ((Zᵀ * Z) u v) ≤ _
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, he]
  simpa using rational_gram_sum_bitLen_le Finset.univ (fun p => W p u) (fun p => W p v)
    hd (fun p _ => hw p u) (fun p _ => hw p v)

end Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.CoefficientSize
