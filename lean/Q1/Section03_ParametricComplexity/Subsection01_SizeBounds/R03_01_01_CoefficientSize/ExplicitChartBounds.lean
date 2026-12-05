import Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.R03_01_01_CoefficientSize.InputProducts
import Mathlib.Algebra.MvPolynomial.Basic

/-! Integer coefficient accounting after clearing denominators before taking
minors. An expansion is allowed to contain the same monomial many times. -/

namespace Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.CoefficientSize

open Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.RationalBasis

theorem bitLenInt_prod_le_card_mul_add_one {ι : Type*} (s : Finset ι) (a : ι → ℤ)
    (B : ℕ) (h : ∀ i ∈ s, bitLenInt (a i) ≤ B) :
    bitLenInt (∏ i ∈ s, a i) ≤ s.card * B + 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bitLenInt]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.add_mul]
    have hprod := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have ht := bitLenInt_mul_le (h i (Finset.mem_insert_self i s)) hprod
    omega

/-- The nominated integer numerator of a product is formed with a shared
denominator. The matrix multiplication itself incurs only one sum overhead. -/
theorem bitLenInt_mat_mul_entry_le {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (B : Matrix (Fin n) (Fin k) ℤ)
    (a b : ℕ) (ha : ∀ i j, bitLenInt (A i j) ≤ a) (hb : ∀ i j, bitLenInt (B i j) ≤ b)
    (i : Fin m) (j : Fin k) :
    bitLenInt ((A * B) i j) ≤ a + b + n.size := by
  rw [Matrix.mul_apply]
  simpa using bitLenInt_sum_uniform_le Finset.univ (fun u : Fin n => A i u * B u j)
    (fun u _ => bitLenInt_mul_le (ha i u) (hb u j))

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

/-- Bound a coefficient of an explicitly expanded integer polynomial, including
the accumulation of terms with identical monomial indices. -/
theorem bitLenInt_coeff_signed_product_expansion
    {σ ι κ : Type*} [Fintype κ] (s : Finset ι) (a : ι → κ → ℤ)
    (exp : ι → σ →₀ ℕ) (B : ℕ)
    (h : ∀ i ∈ s, ∀ j, bitLenInt (a i j) ≤ B) (α : σ →₀ ℕ) :
    bitLenInt ((∑ i ∈ s, MvPolynomial.monomial (exp i) (∏ j, a i j)).coeff α) ≤
      Fintype.card κ * B + 1 + s.card.size := by
  classical
  rw [MvPolynomial.coeff_sum]
  apply bitLenInt_sum_uniform_le
  intro i hi
  rw [MvPolynomial.coeff_monomial]
  split
  · simpa using bitLenInt_prod_le_card_mul_add_one Finset.univ (a i) B
      (fun j _ => h i hi j)
  · simp [bitLenInt]

/-- For a pivot-system expansion of order at most twice the number of
coordinate unknowns, the product and term-count budgets imply the advertised
coefficient constant. The conclusion does not assume a beta bound. -/
theorem fixedPivotBeta_of_expansion {σ ι κ : Type*} [Fintype κ]
    {n L q j : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q) (hL : 1 ≤ L)
    (hj : j ≤ 2 * q * n) (s : Finset ι) (a : ι → κ → ℤ)
    (exp : ι → σ →₀ ℕ) (hκ : Fintype.card κ ≤ 2 * j)
    (hcount : s.card.size ≤ 16 * j * L + L)
    (ha : ∀ i ∈ s, ∀ k, bitLenInt (a i k) ≤ 9 * n ^ 2 * L) (α : σ →₀ ℕ) :
    bitLenInt ((∑ i ∈ s, MvPolynomial.monomial (exp i) (∏ k, a i k)).coeff α) ≤
      240 * q * n ^ 5 * L := by
  have hbudget := bitLenInt_coeff_signed_product_expansion s a exp _ ha α
  have hn2 : 1 ≤ n ^ 2 := one_le_pow_nat hn 2
  have hn3 : 1 ≤ n ^ 3 := one_le_pow_nat hn 3
  have hn35 : n ^ 3 ≤ n ^ 5 := by
    calc n ^ 3 ≤ n ^ 3 * n ^ 2 := by simpa using Nat.mul_le_mul_left (n ^ 3) hn2
      _ = n ^ 5 := by ring
  have hcost : Fintype.card κ * (9 * n ^ 2 * L) + 1 + s.card.size ≤
      240 * q * n ^ 5 * L := calc
    _ ≤ (2 * j) * (9 * n ^ 2 * L) + L + (16 * j * (n ^ 2 * L) + L) := by
      have hc : 16 * j * L ≤ 16 * j * (n ^ 2 * L) := by
        gcongr
        simpa using Nat.mul_le_mul_right L hn2
      exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hκ) hL)
        (hcount.trans (Nat.add_le_add_right hc L))
    _ = 34 * j * (n ^ 2 * L) + 2 * L := by ring
    _ ≤ 34 * (2 * q * n) * (n ^ 2 * L) + 2 * (q * n ^ 3 * L) := by
      gcongr
      have hqn : 1 ≤ q * n ^ 3 := by simpa using Nat.mul_le_mul hq hn3
      simpa using Nat.mul_le_mul_right L hqn
    _ = 70 * q * n ^ 3 * L := by ring
    _ ≤ _ := by gcongr; decide
  exact hbudget.trans hcost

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

end Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.CoefficientSize
