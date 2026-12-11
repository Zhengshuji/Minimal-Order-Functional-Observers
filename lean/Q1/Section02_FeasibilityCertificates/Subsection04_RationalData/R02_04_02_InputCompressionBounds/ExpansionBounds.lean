import Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.R02_04_02_InputCompressionBounds.Claim15Arithmetic
import Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.R02_04_02_InputCompressionBounds.InputProducts
import Mathlib.Algebra.MvPolynomial.Basic

/-!
整数展开的通用系数位长估计：乘积分量界、矩阵乘法条目界、按单项式累加的系数界。
固定阶（03.01.02）与局部坐标邻域（03.01.04）的展开接口都建立在这三条引理上。
-/

namespace Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.InputCompressionBounds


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


end Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.InputCompressionBounds
