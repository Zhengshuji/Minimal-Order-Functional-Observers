import Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.R03_01_01_CoefficientSize.Claim15Arithmetic
import Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.R02_04_01_RationalBasis.RationalBasis
import Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.R03_01_01_CoefficientSize.RatPencilRational

/-!
`Q1/Section03_ParametricComplexity/Subsection01_SizeBounds/R03_01_01_CoefficientSize/InputProducts.lean`

附录 A 结论 28：矩阵元素的位长、乘积矩阵的公共分母与 `h(CA) ≤ 3L`。
-/

namespace Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.CoefficientSize

open Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.RationalBasis

/-- 矩阵单元素的位长不超过整个矩阵的位长。 -/
theorem bitLenRat_apply_le_bitLenMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (i : Fin m) (j : Fin n) : bitLenRat (A i j) ≤ bitLenMat A := by
  unfold bitLenRat
  apply max_le
  · have h := mat_num_eq_div_den_mul_num A i j
    have hd : (A i j).den ≠ 0 := Rat.den_nz (A i j)
    have hq : (A.den / (A i j).den) ≠ 0 := by
      intro h0
      have hpos : 0 < A.den / (A i j).den :=
        Nat.div_pos (Nat.le_of_dvd (mat_den_pos A) (mat_den_dvd A i j)) (Nat.pos_of_ne_zero hd)
      omega
    have hnum : (A i j).num.natAbs ≤ (A.num i j).natAbs := by
      rw [h, Int.natAbs_mul]
      exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr (by exact_mod_cast hq))
    calc bitLenInt (A i j).num = ((A i j).num.natAbs).size := rfl
      _ ≤ ((A.num i j).natAbs).size := Nat.size_le_size hnum
      _ = bitLenInt (A.num i j) := rfl
      _ ≤ bitLenMat A := by
          unfold bitLenMat
          exact le_trans (Finset.le_sup (s := Finset.univ)
            (f := fun p : Fin m × Fin n => bitLenInt (A.num p.1 p.2))
            (Finset.mem_univ (i, j))) (le_max_right _ _)
  · unfold bitLenMat
    exact le_trans (mat_den_size_entry_le A i j) (le_max_left _ _)

/-- 有限和的公共分母：若每项分母都整除 `N`，则和的分母也整除 `N`。 -/
theorem rat_sum_den_dvd {ι : Type*} (s : Finset ι) (f : ι → ℚ) {N : ℕ}
    (h : ∀ i ∈ s, (f i).den ∣ N) : (∑ i ∈ s, f i).den ∣ N := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 : (f a).den ∣ N := h a (Finset.mem_insert_self a s)
    have h2 : (∑ i ∈ s, f i).den ∣ N :=
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    exact (Rat.add_den_dvd_lcm (f a) (∑ i ∈ s, f i)).trans (Nat.lcm_dvd h1 h2)

/-- 乘积矩阵的公共分母整除两个因子的公共分母之积。 -/
theorem mat_mul_den_dvd {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (B : Matrix (Fin n) (Fin k) ℚ) : (A * B).den ∣ A.den * B.den := by
  classical
  apply Matrix.den_dvd_iff.mpr
  intro i j
  rw [Matrix.mul_apply]
  refine rat_sum_den_dvd Finset.univ (fun l => A i l * B l j) ?_
  intro l _
  exact (Rat.mul_den_dvd (A i l) (B l j)).trans
    (Nat.mul_dvd_mul (mat_den_dvd A i l) (mat_den_dvd B l j))

/-- 整数有限和的位长：每项 `≤ B` 时，和多出至多 `log(card)` 位（这里用较松的 `card`）。 -/
theorem bitLenInt_sum_uniform_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) {B : ℕ}
    (h : ∀ i ∈ s, bitLenInt (f i) ≤ B) :
    bitLenInt (∑ i ∈ s, f i) ≤ B + s.card + 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp [bitLenInt]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 : bitLenInt (f a) ≤ B := h a (Finset.mem_insert_self a s)
    have h2 : bitLenInt (∑ i ∈ s, f i) ≤ B + s.card + 1 :=
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h3 := bitLenInt_add_le h1 h2
    have hle : max B (B + s.card + 1) ≤ B + s.card + 1 :=
      max_le (by omega) le_rfl
    omega

/-- **带公分母的求和位长.** 若 `q_i = p_i / N`、每 `p_i` 位长 `≤ B`，则
`∑ q_i` 的位长 `≤ max (B + card + 1) N.size`。 -/
theorem bitLenRat_sum_div_natCast_le {ι : Type*} (s : Finset ι) (p : ι → ℤ)
    {N B : ℕ} (hN : 0 < N) (hp : ∀ i ∈ s, bitLenInt (p i) ≤ B) :
    bitLenRat (∑ i ∈ s, ((p i : ℚ) / (N : ℚ))) ≤ max (B + s.card + 1) N.size := by
  classical
  have hsum : (∑ i ∈ s, ((p i : ℚ) / (N : ℚ))) =
      ((∑ i ∈ s, p i : ℤ) : ℚ) / (N : ℚ) := by
    push_cast
    rw [Finset.sum_div]
  rw [hsum]
  refine le_trans (bitLenRat_div_natCast_le (∑ i ∈ s, p i) hN) (max_le ?_ (le_max_right _ _))
  exact le_trans (bitLenInt_sum_uniform_le s p hp) (le_max_left _ _)


/-- **乘积矩阵元素的公分母表示.** `(A*B) i j` 等于
`(∑_l A.num i l * B.num l j) / (A.den * B.den)`。 -/
theorem mat_mul_entry_eq_sum_div {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (B : Matrix (Fin n) (Fin k) ℚ) (i : Fin m) (j : Fin k) :
    (A * B) i j =
      (∑ l, ((A.num i l : ℚ) * (B.num l j : ℚ))) /
        ((A.den : ℚ) * (B.den : ℚ)) := by
  rw [Matrix.mul_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Matrix.num_div_den A i l, ← Matrix.num_div_den B l j]
  field_simp

end Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.CoefficientSize
