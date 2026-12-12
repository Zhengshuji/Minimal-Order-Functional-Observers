import Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.R02_04_03_InputCompressionBounds.Main

/-!
03.01.04 的局部坐标邻域系数位长界：规定行/候选行分子的位长、`β_Ψ` 展开接口与三个兼容常数。
-/

open Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.InputCompressionBounds
open Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.RationalBasis

namespace Q1.Section03_ParametricComplexity.Subsection03_Parametric.ChartBounds

/-- Rows of the prescribed-pair numerator can be selected directly for the
chart without having to normalize a reduced row-echelon form. -/
theorem prescribed_pair_numerator_bitLen_le {r n k L : ℕ} (hn : 1 ≤ n) (hnL : n ≤ L)
    (L₀ : Matrix (Fin r) (Fin n) ℤ) (M : Matrix (Fin n) (Fin k) ℤ)
    (hL₀ : ∀ i j, bitLenInt (L₀ i j) ≤ L) (hM : ∀ i j, bitLenInt (M i j) ≤ 6 * n * L)
    (i : Fin r) (j : Fin k) :
    bitLenInt ((L₀ * M) i j) ≤ 8 * n * L := by
  have h := bitLenInt_mat_mul_entry_le L₀ M _ _ hL₀ hM i j
  have hs := (nat_size_le_self n).trans hnL
  have hL : L ≤ n * L := by simpa using Nat.mul_le_mul_right L hn
  exact h.trans (by nlinarith)

/-- The integer joint kernel supplies the coordinates of candidate rows.
A basis chosen among these rows inherits this bound. -/
theorem candidate_pair_numerator_bitLen_le {r d n k L : ℕ}
    (hn : 1 ≤ n) (hnL : n ≤ L) (hd : d ≤ n)
    (K : Matrix (Fin r) (Fin d) ℤ) (T : Matrix (Fin d) (Fin k) ℤ)
    (hK : ∀ i j, bitLenInt (K i j) ≤ 16 * n ^ 2 * L)
    (hT : ∀ i j, bitLenInt (T i j) ≤ 6 * n * L)
    (i : Fin r) (j : Fin k) :
    bitLenInt ((K * T) i j) ≤ 23 * n ^ 2 * L := by
  have h := bitLenInt_mat_mul_entry_le K T _ _ hK hT i j
  have hs : d.size ≤ L := (nat_size_le_self d).trans (hd.trans hnL)
  have hLn : L ≤ n * L := by simpa using Nat.mul_le_mul_right L hn
  have hn2 : n ≤ n ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_left n hn
  have hLn2 := Nat.mul_le_mul_right L hn2
  exact h.trans (by nlinarith)

/-- Bound one coefficient of the expanded integer Grassmann-chart
polynomials using the determinant order and the term-count budget. -/
theorem grassmannBeta_of_expansion {σ ι κ : Type*} [Fintype κ]
    {n L : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L)
    (s : Finset ι) (a : ι → κ → ℤ) (exp : ι → σ →₀ ℕ)
    (hκ : Fintype.card κ ≤ 2 * n) (hcount : s.card.size ≤ 11 * n * L)
    (ha : ∀ i ∈ s, ∀ k, bitLenInt (a i k) ≤ 25 * n ^ 2 * L) (α : σ →₀ ℕ) :
    bitLenInt ((∑ i ∈ s, MvPolynomial.monomial (exp i) (∏ k, a i k)).coeff α) ≤
      78500 * n ^ 9 * L := by
  have h := bitLenInt_coeff_signed_product_expansion s a exp _ ha α
  have hn3 : n ≤ n ^ 3 := by
    calc n ≤ n * n ^ 2 := by simpa using Nat.mul_le_mul_left n (one_le_pow_nat hn 2)
      _ = n ^ 3 := by ring
  have hL3 : L ≤ n ^ 3 * L := by
    simpa using Nat.mul_le_mul_right L (one_le_pow_nat hn 3)
  have hthird : n ^ 3 ≤ n ^ 9 := by
    calc n ^ 3 ≤ n ^ 3 * n ^ 6 := by
          simpa using Nat.mul_le_mul_left (n ^ 3) (one_le_pow_nat hn 6)
      _ = n ^ 9 := by ring
  refine h.trans ?_
  calc
    _ ≤ (2 * n) * (25 * n ^ 2 * L) + (n ^ 3 * L) + 11 * (n ^ 3) * L :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hκ) (hL.trans hL3))
        (hcount.trans (by gcongr))
    _ = 62 * n ^ 3 * L := by ring
    _ ≤ _ := by gcongr; decide

/-- The chart estimates are strong enough to retain all three advertised
chart constants. -/
theorem explicit_chart_constants {n L hE₀ hEQ β : ℕ} (hn : 1 ≤ n)
    (h₀ : hE₀ ≤ 8 * n * L) (hQ : hEQ ≤ 23 * n ^ 2 * L)
    (hβ : β ≤ 56 * n ^ 3 * L) :
    hE₀ ≤ 130 * n ^ 4 * L ∧ hEQ ≤ 39000 * n ^ 8 * L ∧ β ≤ 78500 * n ^ 9 * L := by
  have h₀' : n ≤ n ^ 4 := le_fourth hn
  have hQ' : n ^ 2 ≤ n ^ 8 := by
    calc n ^ 2 ≤ n ^ 2 * n ^ 6 := by
           simpa using Nat.mul_le_mul_left (n ^ 2) (one_le_pow_nat hn 6)
      _ = n ^ 8 := by ring
  have hβ' : n ^ 3 ≤ n ^ 9 := by
    calc n ^ 3 ≤ n ^ 3 * n ^ 6 := by
           simpa using Nat.mul_le_mul_left (n ^ 3) (one_le_pow_nat hn 6)
      _ = n ^ 9 := by ring
  exact ⟨h₀.trans (by gcongr; decide), hQ.trans (by gcongr; decide),
    hβ.trans (by gcongr; decide)⟩


end Q1.Section03_ParametricComplexity.Subsection03_Parametric.ChartBounds
