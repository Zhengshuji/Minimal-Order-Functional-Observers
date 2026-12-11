import Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.R02_04_03_InputCompressionBounds.Main

/-!
03.01.02 的系数位长展开接口：`β_Φ ≤ 240 q n^5 L`。
-/

open Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.InputCompressionBounds
open Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.RationalBasis

namespace Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.CoefficientSize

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


end Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.CoefficientSize
