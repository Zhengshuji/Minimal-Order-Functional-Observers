import Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.R02_04_03_InputCompressionBounds.Main

/-!
03.01.03 的 `(R0)` 规模与位操作计数：未知量/方程数、`τ₁ ≤ 61n³L`、
中间量 `126n⁶L`、`127008 n²¹ L²`。
-/

open Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.InputCompressionBounds
open Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.RationalBasis

namespace Q1.Section03_ParametricComplexity.Subsection04_UnifiedComplexity.R0Complexity

/-- **结论 32 的未知量计数**：`(2ω-1)qω ≤ 2n³`（`ω,q ≤ n`）。 -/
theorem unknown_count_le {ω q n : ℕ} (hω : ω ≤ n) (hq : q ≤ n) (hn : 1 ≤ n) :
    (2 * ω - 1) * q * ω ≤ 2 * n ^ 3 := by
  have h1 : 2 * ω - 1 ≤ 2 * n := by omega
  calc (2 * ω - 1) * q * ω ≤ (2 * n) * n * n :=
        Nat.mul_le_mul (Nat.mul_le_mul h1 hq) hω
    _ = 2 * n ^ 3 := by ring

/-- **结论 32 的方程计数**：`2ω³ ≤ 2n³`（`ω ≤ n`）。 -/
theorem equation_count_le {ω n : ℕ} (hω : ω ≤ n) : 2 * ω ^ 3 ≤ 2 * n ^ 3 := by
  have h : ω ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hω 3
  exact Nat.mul_le_mul_left 2 h


/-- **结论 32 的 `τ₁ ≤ 61n³L`**：`(2n+1)·20n²L + log(2n+1) ≤ 61n³L`（`1≤n`、`4≤L`）。 -/
theorem tau1_le {n L : ℕ} (hn : 1 ≤ n) (hL4 : 4 ≤ L) :
    (2 * n + 1) * (20 * n ^ 2 * L) + (2 * n + 1).size ≤ 61 * n ^ 3 * L := by
  have h23 : n ^ 2 ≤ n ^ 3 := by
    calc n ^ 2 = n ^ 2 * 1 := (Nat.mul_one _).symm
      _ ≤ n ^ 2 * n := Nat.mul_le_mul_left _ hn
      _ = n ^ 3 := by ring
  have hmain : (2 * n + 1) * (20 * n ^ 2 * L) ≤ 60 * n ^ 3 * L := by
    have h1 : (2 * n + 1) * (20 * n ^ 2 * L) = 40 * n ^ 3 * L + 20 * n ^ 2 * L := by ring
    have h2 : 20 * n ^ 2 * L ≤ 20 * n ^ 3 * L :=
      Nat.mul_le_mul_right L (Nat.mul_le_mul_left 20 h23)
    have h3 : 40 * n ^ 3 * L + 20 * n ^ 3 * L = 60 * n ^ 3 * L := by ring
    calc (2 * n + 1) * (20 * n ^ 2 * L) = 40 * n ^ 3 * L + 20 * n ^ 2 * L := h1
      _ ≤ 40 * n ^ 3 * L + 20 * n ^ 3 * L := Nat.add_le_add (le_refl _) h2
      _ = 60 * n ^ 3 * L := h3
  have hL1 : 1 ≤ L := by omega
  have hsize : (2 * n + 1).size ≤ n ^ 3 * L := by
    have hs : (2 * n + 1).size ≤ 2 * n + 1 :=
      Nat.size_le.mpr (2 * n + 1).lt_two_pow_self
    have h2n1' : 2 * n + 1 ≤ n ^ 3 * L := by
      rcases (by omega : n = 1 ∨ 2 ≤ n) with h1n | h2n
      · subst h1n
        omega
      · have h2n1 : 2 * n + 1 ≤ n ^ 3 := by
          have h : (2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast h2n
          have h' : 2 * (n : ℤ) + 1 ≤ (n : ℤ) ^ 3 := by nlinarith [sq_nonneg (n : ℤ)]
          exact_mod_cast h'
        have h3 : n ^ 3 ≤ n ^ 3 * L := by
          calc n ^ 3 = n ^ 3 * 1 := (Nat.mul_one _).symm
            _ ≤ n ^ 3 * L := Nat.mul_le_mul_left _ hL1
        omega
    omega
  calc (2 * n + 1) * (20 * n ^ 2 * L) + (2 * n + 1).size
      ≤ 60 * n ^ 3 * L + n ^ 3 * L := Nat.add_le_add hmain hsize
    _ = 61 * n ^ 3 * L := by ring


/-- **结论 32 的中间整数位长（较松常数）**：`M = 2n³`、`τ₁ = 61n³L` 时
`M·τ₁ + log M! + 1 ≤ 126n⁶L`（`1≤n`、`4≤L`）。
论文的 `123n⁶L` 需要更细的 `M.size < M` 估计。 -/
theorem Mtau1_le {n L : ℕ} (hn : 1 ≤ n) (hL4 : 4 ≤ L) :
    (2 * n ^ 3) * (61 * n ^ 3 * L) + bitLenInt ((2 * n ^ 3).factorial) + 1
      ≤ 126 * n ^ 6 * L := by
  have hM1 : 1 ≤ 2 * n ^ 3 := by
    have hpos : 0 < n := lt_of_lt_of_le (by decide : 0 < 1) hn
    have h : 0 < n ^ 3 := pow_pos hpos 3
    omega
  have hfac : bitLenInt ((2 * n ^ 3).factorial) ≤ (2 * n ^ 3) * (2 * n ^ 3).size :=
    bitLenInt_factorial_le_rat hM1
  have hsize : (2 * n ^ 3).size ≤ 2 * n ^ 3 :=
    Nat.size_le.mpr (2 * n ^ 3).lt_two_pow_self
  have hfac4 : bitLenInt ((2 * n ^ 3).factorial) ≤ 4 * n ^ 6 := by
    calc bitLenInt ((2 * n ^ 3).factorial) ≤ (2 * n ^ 3) * (2 * n ^ 3).size := hfac
      _ ≤ (2 * n ^ 3) * (2 * n ^ 3) := Nat.mul_le_mul_left _ hsize
      _ = 4 * n ^ 6 := by ring
  have hprod : (2 * n ^ 3) * (61 * n ^ 3 * L) = 122 * n ^ 6 * L := by ring
  have hrest : 4 * n ^ 6 + 1 ≤ 4 * n ^ 6 * L := by
    have hn6 : 1 ≤ n ^ 6 := by
      have hpos : 0 < n := lt_of_lt_of_le (by decide : 0 < 1) hn
      exact Nat.succ_le_of_lt (pow_pos hpos 6)
    have h1 : 4 * n ^ 6 + 1 ≤ 5 * n ^ 6 := by omega
    have h2 : 5 * n ^ 6 ≤ 4 * n ^ 6 * 4 := by
      have h16 : 5 * n ^ 6 ≤ 16 * n ^ 6 := Nat.mul_le_mul_right _ (by decide : 5 ≤ 16)
      calc 5 * n ^ 6 ≤ 16 * n ^ 6 := h16
        _ = 4 * n ^ 6 * 4 := by ring
    have h3 : 4 * n ^ 6 * 4 ≤ 4 * n ^ 6 * L := Nat.mul_le_mul_left _ hL4
    exact le_trans h1 (le_trans h2 h3)
  calc (2 * n ^ 3) * (61 * n ^ 3 * L) + bitLenInt ((2 * n ^ 3).factorial) + 1
      = 122 * n ^ 6 * L + bitLenInt ((2 * n ^ 3).factorial) + 1 := by rw [hprod]
    _ ≤ 122 * n ^ 6 * L + 4 * n ^ 6 + 1 := by
        exact Nat.add_le_add (Nat.add_le_add (le_refl _) hfac4) (le_refl _)
    _ = 122 * n ^ 6 * L + (4 * n ^ 6 + 1) := by ring
    _ ≤ 122 * n ^ 6 * L + 4 * n ^ 6 * L := Nat.add_le_add_left hrest _
    _ = 126 * n ^ 6 * L := by ring


/-- **结论 32 的运算计数**：`M = 2n³` 次消元的立方计数 `(2n³)³ = 8n⁹`。 -/
theorem ops_cube {n : ℕ} : (2 * n ^ 3) ^ 3 = 8 * n ^ 9 := by ring

/-- **结论 32 的位操作计数**：每次 `O(B²)`（`B = 126n⁶L`）乘 `8n⁹` 次，得
`127008 n²¹ L² = O(n²¹L²)`。 -/
theorem bit_ops_le {n L : ℕ} :
    (2 * n ^ 3) ^ 3 * (126 * n ^ 6 * L) ^ 2 = 127008 * n ^ 21 * L ^ 2 := by ring



end Q1.Section03_ParametricComplexity.Subsection04_UnifiedComplexity.R0Complexity
