import Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.R02_04_02_InputCompressionBounds.InputDerivedBitLength
import Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.R02_04_02_InputCompressionBounds.Claim15Arithmetic
import Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.R02_04_02_InputCompressionBounds.ExpansionBounds
import Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.R02_04_02_InputCompressionBounds.InputProducts
import Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.R02_04_01_RationalBasis.RationalBasis
import Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.R02_04_01_RationalBasis.ChartData

/-!
02.04.02 的行对矩阵：`M_pair = [N | AN]` 的共同分母表示、`h(AN) ≤ 18n²L` 与
零化子 `D` 的 `112n⁴L` 界。窗口 Gram 部分在 03.01.02。
-/


namespace Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.InputCompressionBounds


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


end Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.InputCompressionBounds
