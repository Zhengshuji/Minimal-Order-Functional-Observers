import Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.R03_01_01_CoefficientSize.Claim15Arithmetic
import Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.R02_04_01_RationalBasis.RationalBasis
import Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.R03_01_01_CoefficientSize.RatPencilRational
import Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.R02_04_01_RationalBasis.ChartData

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

/-- 整数有限和的位长：每项 `≤ B` 时，和多出至多 `log(card)` 位。 -/
theorem bitLenInt_sum_uniform_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) {B : ℕ}
    (h : ∀ i ∈ s, bitLenInt (f i) ≤ B) :
    bitLenInt (∑ i ∈ s, f i) ≤ B + s.card.size := by
  classical
  by_cases hs : s.Nonempty
  · have h_abs : ∀ i ∈ s, |f i| < (2 : ℤ) ^ B := by
      intro i hi
      have hle : (2 : ℤ) ^ bitLenInt (f i) ≤ (2 : ℤ) ^ B := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num : (0:ℕ) < 2) (h i hi)
      exact lt_of_lt_of_le (bitLenInt_abs_lt (f i)) hle
    have hsum_abs : |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| :=
      Finset.abs_sum_le_sum_abs f s
    have hlt : (∑ i ∈ s, |f i|) < (s.card : ℤ) * (2 : ℤ) ^ B := by
      calc (∑ i ∈ s, |f i|) < ∑ _i ∈ s, (2 : ℤ) ^ B :=
            Finset.sum_lt_sum (fun i hi => le_of_lt (h_abs i hi))
              (by obtain ⟨i, hi⟩ := hs; exact ⟨i, hi, h_abs i hi⟩)
        _ = (s.card : ℤ) * (2 : ℤ) ^ B := by simp [Finset.sum_const]
    have hcard_lt : (s.card : ℤ) < (2 : ℤ) ^ s.card.size := by
      exact_mod_cast Nat.lt_size_self s.card
    have hprod : (s.card : ℤ) * (2 : ℤ) ^ B ≤
        (2 : ℤ) ^ s.card.size * (2 : ℤ) ^ B :=
      mul_le_mul_of_nonneg_right (le_of_lt hcard_lt) (by positivity)
    have hpow : (2 : ℤ) ^ s.card.size * (2 : ℤ) ^ B = (2 : ℤ) ^ (s.card.size + B) := by
      rw [← pow_add]
    have hlt' : |∑ i ∈ s, f i| < (2 : ℤ) ^ (s.card.size + B) := by
      calc |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| := hsum_abs
        _ < (s.card : ℤ) * (2 : ℤ) ^ B := hlt
        _ ≤ (2 : ℤ) ^ s.card.size * (2 : ℤ) ^ B := hprod
        _ = (2 : ℤ) ^ (s.card.size + B) := hpow
    have hnat : (∑ i ∈ s, f i).natAbs < 2 ^ (s.card.size + B) := by
      have h := Int.natAbs_lt_natAbs_of_nonneg_of_lt
        (show (0 : ℤ) ≤ |∑ i ∈ s, f i| by positivity) hlt'
      simpa [Int.natAbs_abs, Int.natAbs_pow] using h
    have hsize := Nat.size_le.mpr hnat
    show (∑ i ∈ s, f i).natAbs.size ≤ B + s.card.size
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp [bitLenInt]

/-- **带公分母的求和位长.** 若 `q_i = p_i / N`、每 `p_i` 位长 `≤ B`，则
`∑ q_i` 的位长 `≤ max (B + card.size) N.size`。 -/
theorem bitLenRat_sum_div_natCast_le {ι : Type*} (s : Finset ι) (p : ι → ℤ)
    {N B : ℕ} (hN : 0 < N) (hp : ∀ i ∈ s, bitLenInt (p i) ≤ B) :
    bitLenRat (∑ i ∈ s, ((p i : ℚ) / (N : ℚ))) ≤ max (B + s.card.size) N.size := by
  classical
  have hsum : (∑ i ∈ s, ((p i : ℚ) / (N : ℚ))) =
      ((∑ i ∈ s, p i : ℤ) : ℚ) / (N : ℚ) := by
    push_cast
    rw [Finset.sum_div]
  rw [hsum]
  refine le_trans (bitLenRat_div_natCast_le (∑ i ∈ s, p i) hN) (max_le ?_ (le_max_right _ _))
  exact le_trans (bitLenInt_sum_uniform_le s p hp) (le_max_left _ _)

/-- 纯算术：`n.size ≤ L`、`N ≤ 2L` 时，`max (2L+n.size) N ≤ 3L`。 -/
theorem max_two_mul_add_le {L n N : ℕ} (hn : n.size ≤ L) (hN : N ≤ 2 * L) :
    max (2 * L + n.size) N ≤ 3 * L := by
  apply max_le
  · omega
  · omega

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

/-- **矩阵乘积单元素的位长（结论 28 的入口）.** 若 `A`、`B` 的元素位长 `≤ L`，
内维 `n ≤ L` 且 `1 ≤ L`，则 `(A*B) i j` 的位长 `≤ 3L`。 -/
theorem bitLenRat_mul_entry_le {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (B : Matrix (Fin n) (Fin k) ℚ) (i : Fin m) (j : Fin k) {L : ℕ}
    (hA : bitLenMat A ≤ L) (hB : bitLenMat B ≤ L) (hn : n ≤ L) (hL : 1 ≤ L) :
    bitLenRat ((A * B) i j) ≤ 3 * L := by
  classical
  have hN : 0 < A.den * B.den := Nat.mul_pos (mat_den_pos A) (mat_den_pos B)
  have hterm : ∀ l ∈ (Finset.univ : Finset (Fin n)),
      bitLenInt (A.num i l * B.num l j) ≤ 2 * L := by
    intro l _
    have h1 : bitLenInt (A.num i l) ≤ L :=
      le_trans (mat_bitLenInt_num_le_bitLenMat A i l) hA
    have h2 : bitLenInt (B.num l j) ≤ L :=
      le_trans (mat_bitLenInt_num_le_bitLenMat B l j) hB
    exact le_trans (bitLenInt_mul_le h1 h2) (by omega)
  have hsum := bitLenRat_sum_div_natCast_le (Finset.univ : Finset (Fin n))
    (fun l => A.num i l * B.num l j) hN hterm
  have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
  rw [hcard] at hsum
  have hEq : (∑ l, ((A.num i l : ℚ) * (B.num l j : ℚ)) /
        ((A.den : ℚ) * (B.den : ℚ))) =
      ∑ l, ((A.num i l * B.num l j : ℤ) : ℚ) / ((A.den * B.den : ℕ) : ℚ) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    push_cast
    ring
  rw [mat_mul_entry_eq_sum_div A B i j, Finset.sum_div, hEq]
  have hdenle : (A.den * B.den).size ≤ 2 * L := by
    have h1 : A.den.size ≤ L := le_trans (mat_den_size_le_bitLenMat A) hA
    have h2 : B.den.size ≤ L := le_trans (mat_den_size_le_bitLenMat B) hB
    exact le_trans (nat_size_mul_le A.den B.den) (by omega)
  have hnsize : n.size ≤ L := by
    rw [Nat.size_le]
    exact lt_of_le_of_lt hn L.lt_two_pow_self
  exact le_trans hsum (max_two_mul_add_le hnsize hdenle)


/-- **放大分子的关键恒等式.** 设 `c = (A.den*B.den)/(A*B).den`，则
`(A*B).num i j * c = ∑_l A.num i l * B.num l j`。 -/
theorem mat_mul_num_mul_div_le_sum {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (B : Matrix (Fin n) (Fin k) ℚ) (i : Fin m) (j : Fin k) :
    let c := A.den * B.den / (A * B).den
    ((A * B).num i j : ℤ) * c = ∑ l, A.num i l * B.num l j := by
  intro c
  have hden_dvd : (A * B).den ∣ A.den * B.den := mat_mul_den_dvd A B
  have hc : (A * B).den * c = A.den * B.den := Nat.mul_div_cancel' hden_dvd
  have hq : ((A * B).num i j : ℚ) * (c : ℚ) =
      ((∑ l, A.num i l * B.num l j : ℤ) : ℚ) := by
    have hnum : ((A * B).num i j : ℚ) = ((A * B).den : ℚ) * (A * B) i j := by
      have h := Matrix.num_div_den (A * B) i j
      rw [div_eq_iff] at h
      · linear_combination h
      · exact_mod_cast (Matrix.den_ne_zero (A * B))
    have hcQ : ((A * B).den : ℚ) * (c : ℚ) = ((A.den : ℚ) * (B.den : ℚ)) := by
      have hcast : ((A.den * B.den : ℕ) : ℚ) = (A.den : ℚ) * (B.den : ℚ) := by
        push_cast
        ring
      rw [← hcast]
      exact_mod_cast hc
    rw [hnum, mat_mul_entry_eq_sum_div A B i j]
    calc ((A * B).den : ℚ) * ((∑ l, (A.num i l : ℚ) * (B.num l j : ℚ)) /
          ((A.den : ℚ) * (B.den : ℚ))) * (c : ℚ)
        = (((A * B).den : ℚ) * (c : ℚ)) *
            ((∑ l, (A.num i l : ℚ) * (B.num l j : ℚ)) / ((A.den : ℚ) * (B.den : ℚ))) := by ring
      _ = ((A.den : ℚ) * (B.den : ℚ)) *
            ((∑ l, (A.num i l : ℚ) * (B.num l j : ℚ)) / ((A.den : ℚ) * (B.den : ℚ))) := by rw [hcQ]
      _ = ∑ l, (A.num i l : ℚ) * (B.num l j : ℚ) := by
            have hAden : (A.den : ℚ) ≠ 0 := by exact_mod_cast (mat_den_pos A).ne'
            have hBden : (B.den : ℚ) ≠ 0 := by exact_mod_cast (mat_den_pos B).ne'
            field_simp [hAden, hBden] <;> ring
      _ = ((∑ l, A.num i l * B.num l j : ℤ) : ℚ) := by
            push_cast
            ring
  apply Int.cast_injective (α := ℚ)
  push_cast
  push_cast at hq
  exact hq

/-- **矩阵乘积的位长（结论 28：`h(CA) ≤ 3L`）.** -/
theorem bitLenMat_mul_le {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (B : Matrix (Fin n) (Fin k) ℚ) {L : ℕ}
    (hA : bitLenMat A ≤ L) (hB : bitLenMat B ≤ L) (hn : n ≤ L) (hL : 1 ≤ L) :
    bitLenMat (A * B) ≤ 3 * L := by
  classical
  unfold bitLenMat
  refine max_le ?_ ?_
  · have hden := mat_mul_den_dvd A B
    have hle := Nat.le_of_dvd (Nat.mul_pos (mat_den_pos A) (mat_den_pos B)) hden
    have h1 : A.den.size ≤ L := le_trans (mat_den_size_le_bitLenMat A) hA
    have h2 : B.den.size ≤ L := le_trans (mat_den_size_le_bitLenMat B) hB
    have h3 : (A * B).den.size ≤ A.den.size + B.den.size :=
      le_trans (Nat.size_le_size hle) (nat_size_mul_le A.den B.den)
    omega
  · refine Finset.sup_le ?_
    rintro ⟨i, j⟩ _
    change bitLenInt ((A * B).num i j) ≤ 3 * L
    set c := A.den * B.den / (A * B).den with hcdef
    have hden_dvd : (A * B).den ∣ A.den * B.den := mat_mul_den_dvd A B
    have hcpos : 0 < c :=
      Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos (mat_den_pos A) (mat_den_pos B)) hden_dvd)
        (mat_den_pos (A * B))
    have hkey := mat_mul_num_mul_div_le_sum A B i j
    have hnat : ((A * B).num i j).natAbs ≤ (∑ l, A.num i l * B.num l j).natAbs := by
      have := congr_arg Int.natAbs hkey
      rw [Int.natAbs_mul] at this
      have hEq : ((A * B).num i j).natAbs * c =
          (∑ l, A.num i l * B.num l j).natAbs := this
      calc ((A * B).num i j).natAbs ≤ ((A * B).num i j).natAbs * c := by
            calc ((A * B).num i j).natAbs = ((A * B).num i j).natAbs * 1 := (Nat.mul_one _).symm
              _ ≤ ((A * B).num i j).natAbs * c := Nat.mul_le_mul_left _ hcpos
        _ = (∑ l, A.num i l * B.num l j).natAbs := hEq
    have hterm : ∀ l ∈ (Finset.univ : Finset (Fin n)),
        bitLenInt (A.num i l * B.num l j) ≤ 2 * L := by
      intro l _
      have h1 : bitLenInt (A.num i l) ≤ L :=
        le_trans (mat_bitLenInt_num_le_bitLenMat A i l) hA
      have h2 : bitLenInt (B.num l j) ≤ L :=
        le_trans (mat_bitLenInt_num_le_bitLenMat B l j) hB
      exact le_trans (bitLenInt_mul_le h1 h2) (by omega)
    have hsum := bitLenInt_sum_uniform_le (Finset.univ : Finset (Fin n))
      (fun l => A.num i l * B.num l j) hterm
    have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
    rw [hcard] at hsum
    have hnsize : n.size ≤ L := by
      rw [Nat.size_le]
      exact lt_of_le_of_lt hn L.lt_two_pow_self
    calc bitLenInt ((A * B).num i j) = ((A * B).num i j).natAbs.size := rfl
      _ ≤ (∑ l, A.num i l * B.num l j).natAbs.size := Nat.size_le_size hnat
      _ = bitLenInt (∑ l, A.num i l * B.num l j) := rfl
      _ ≤ 2 * L + n.size := hsum
      _ ≤ 3 * L := by omega


/-- **乘积元素位长（不同预算）.** 若 `A`、`B` 的位长分别 `≤ LA`、`≤ LB`，
内维 `n.size ≤ LA + LB`，则 `(A*B) i j` 的位长 `≤ LA + LB + n.size`。 -/
theorem bitLenRat_mul_entry_le_add {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (B : Matrix (Fin n) (Fin k) ℚ) (i : Fin m) (j : Fin k) {LA LB : ℕ}
    (hA : bitLenMat A ≤ LA) (hB : bitLenMat B ≤ LB) (hn : n.size ≤ LA + LB) :
    bitLenRat ((A * B) i j) ≤ LA + LB + n.size := by
  classical
  have hN : 0 < A.den * B.den := Nat.mul_pos (mat_den_pos A) (mat_den_pos B)
  have hterm : ∀ l ∈ (Finset.univ : Finset (Fin n)),
      bitLenInt (A.num i l * B.num l j) ≤ LA + LB := by
    intro l _
    have h1 : bitLenInt (A.num i l) ≤ LA :=
      le_trans (mat_bitLenInt_num_le_bitLenMat A i l) hA
    have h2 : bitLenInt (B.num l j) ≤ LB :=
      le_trans (mat_bitLenInt_num_le_bitLenMat B l j) hB
    exact bitLenInt_mul_le h1 h2
  have hsum := bitLenRat_sum_div_natCast_le (Finset.univ : Finset (Fin n))
    (fun l => A.num i l * B.num l j) hN hterm
  have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
  rw [hcard] at hsum
  have hEq : (∑ l, ((A.num i l : ℚ) * (B.num l j : ℚ)) /
        ((A.den : ℚ) * (B.den : ℚ))) =
      ∑ l, ((A.num i l * B.num l j : ℤ) : ℚ) / ((A.den * B.den : ℕ) : ℚ) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    push_cast
    ring
  rw [mat_mul_entry_eq_sum_div A B i j, Finset.sum_div, hEq]
  have hdenle : (A.den * B.den).size ≤ LA + LB := by
    have h1 : A.den.size ≤ LA := le_trans (mat_den_size_le_bitLenMat A) hA
    have h2 : B.den.size ≤ LB := le_trans (mat_den_size_le_bitLenMat B) hB
    exact le_trans (nat_size_mul_le A.den B.den) (by omega)
  omega

/-- **矩阵乘积位长（不同预算）.** `bitLenMat (A*B) ≤ LA + LB + n.size`。 -/
theorem bitLenMat_mul_le_add {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (B : Matrix (Fin n) (Fin k) ℚ) {LA LB : ℕ}
    (hA : bitLenMat A ≤ LA) (hB : bitLenMat B ≤ LB) (hn : n.size ≤ LA + LB) :
    bitLenMat (A * B) ≤ LA + LB + n.size := by
  classical
  unfold bitLenMat
  refine max_le ?_ ?_
  · have hden := mat_mul_den_dvd A B
    have hle := Nat.le_of_dvd (Nat.mul_pos (mat_den_pos A) (mat_den_pos B)) hden
    have h1 : A.den.size ≤ LA := le_trans (mat_den_size_le_bitLenMat A) hA
    have h2 : B.den.size ≤ LB := le_trans (mat_den_size_le_bitLenMat B) hB
    have h3 : (A * B).den.size ≤ A.den.size + B.den.size :=
      le_trans (Nat.size_le_size hle) (nat_size_mul_le A.den B.den)
    omega
  · refine Finset.sup_le ?_
    rintro ⟨i, j⟩ _
    change bitLenInt ((A * B).num i j) ≤ LA + LB + n.size
    set c := A.den * B.den / (A * B).den with hcdef
    have hden_dvd : (A * B).den ∣ A.den * B.den := mat_mul_den_dvd A B
    have hcpos : 0 < c :=
      Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos (mat_den_pos A) (mat_den_pos B)) hden_dvd)
        (mat_den_pos (A * B))
    have hkey := mat_mul_num_mul_div_le_sum A B i j
    have hnat : ((A * B).num i j).natAbs ≤ (∑ l, A.num i l * B.num l j).natAbs := by
      have := congr_arg Int.natAbs hkey
      rw [Int.natAbs_mul] at this
      have hEq : ((A * B).num i j).natAbs * c =
          (∑ l, A.num i l * B.num l j).natAbs := this
      calc ((A * B).num i j).natAbs ≤ ((A * B).num i j).natAbs * c := by
            calc ((A * B).num i j).natAbs = ((A * B).num i j).natAbs * 1 := (Nat.mul_one _).symm
              _ ≤ ((A * B).num i j).natAbs * c := Nat.mul_le_mul_left _ hcpos
        _ = (∑ l, A.num i l * B.num l j).natAbs := hEq
    have hterm : ∀ l ∈ (Finset.univ : Finset (Fin n)),
        bitLenInt (A.num i l * B.num l j) ≤ LA + LB := by
      intro l _
      have h1 : bitLenInt (A.num i l) ≤ LA :=
        le_trans (mat_bitLenInt_num_le_bitLenMat A i l) hA
      have h2 : bitLenInt (B.num l j) ≤ LB :=
        le_trans (mat_bitLenInt_num_le_bitLenMat B l j) hB
      exact bitLenInt_mul_le h1 h2
    have hsum := bitLenInt_sum_uniform_le (Finset.univ : Finset (Fin n))
      (fun l => A.num i l * B.num l j) hterm
    have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
    rw [hcard] at hsum
    calc bitLenInt ((A * B).num i j) = ((A * B).num i j).natAbs.size := rfl
      _ ≤ (∑ l, A.num i l * B.num l j).natAbs.size := Nat.size_le_size hnat
      _ = bitLenInt (∑ l, A.num i l * B.num l j) := rfl
      _ ≤ LA + LB + n.size := hsum


/-- **矩阵放大分子的位长.** `bitLenInt (A.num i j) ≤ A.den.size + bitLenRat (A i j)`。 -/
theorem bitLenInt_num_le_den_add {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (i : Fin m) (j : Fin n) :
    bitLenInt (A.num i j) ≤ A.den.size + bitLenRat (A i j) := by
  unfold bitLenInt
  rw [mat_num_eq_div_den_mul_num A i j, Int.natAbs_mul]
  simp only [Int.natAbs_natCast]
  have h1 : ((A.den / (A i j).den) * ((A i j).num).natAbs).size ≤
      (A.den / (A i j).den).size + (((A i j).num).natAbs).size :=
    nat_size_mul_le _ _
  have h2 : (A.den / (A i j).den).size ≤ A.den.size :=
    Nat.size_le_size (Nat.div_le_self _ _)
  have h3 : (((A i j).num).natAbs).size ≤ bitLenRat (A i j) :=
    bitLenInt_num_le_bitLenRat (A i j)
  omega

/-- **乘积元素位长（元素界 + 公共分母界）.** 若 `A`、`B` 的逐元素位长分别 `≤ LA`、`≤ LB`，
公共分母位长分别 `≤ DA`、`≤ DB`，且 `n.size ≤ DA + DB`，则
`(A*B) i j` 的位长 `≤ DA + DB + LA + LB + n.size`。 -/
theorem bitLenRat_mul_entry_le_of_den {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (B : Matrix (Fin n) (Fin k) ℚ) (i : Fin m) (j : Fin k) {LA LB DA DB : ℕ}
    (hA : ∀ i l, bitLenRat (A i l) ≤ LA) (hB : ∀ l j, bitLenRat (B l j) ≤ LB)
    (hAd : A.den.size ≤ DA) (hBd : B.den.size ≤ DB) (hn : n.size ≤ DA + DB) :
    bitLenRat ((A * B) i j) ≤ DA + DB + LA + LB + n.size := by
  classical
  have hN : 0 < A.den * B.den := Nat.mul_pos (mat_den_pos A) (mat_den_pos B)
  have hterm : ∀ l ∈ (Finset.univ : Finset (Fin n)),
      bitLenInt (A.num i l * B.num l j) ≤ DA + LA + (DB + LB) := by
    intro l _
    have h1 : bitLenInt (A.num i l) ≤ DA + LA := by
      have := bitLenInt_num_le_den_add A i l
      have := hA i l
      omega
    have h2 : bitLenInt (B.num l j) ≤ DB + LB := by
      have := bitLenInt_num_le_den_add B l j
      have := hB l j
      omega
    exact bitLenInt_mul_le h1 h2
  have hsum := bitLenRat_sum_div_natCast_le (Finset.univ : Finset (Fin n))
    (fun l => A.num i l * B.num l j) hN hterm
  have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
  rw [hcard] at hsum
  have hEq : (∑ l, ((A.num i l : ℚ) * (B.num l j : ℚ)) /
        ((A.den : ℚ) * (B.den : ℚ))) =
      ∑ l, ((A.num i l * B.num l j : ℤ) : ℚ) / ((A.den * B.den : ℕ) : ℚ) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    push_cast
    ring
  rw [mat_mul_entry_eq_sum_div A B i j, Finset.sum_div, hEq]
  have hdenle : (A.den * B.den).size ≤ DA + DB := by
    exact le_trans (nat_size_mul_le A.den B.den) (by omega)
  omega


/-- 有理数 `a/b`（`a,b : ℤ`）的分母整除 `|b|`。 -/
theorem rat_div_den_dvd_int (a : ℤ) (b : ℤ) (hb : b ≠ 0) :
    (((a : ℚ) / (b : ℚ))).den ∣ b.natAbs := by
  rw [Rat.intCast_div_eq_divInt a b]
  have h := Rat.den_dvd a b
  have h' : ((Rat.divInt a b).den : ℤ).natAbs ∣ b.natAbs := Int.natAbs_dvd_natAbs.mpr h
  simpa using h' 

/-- 子矩阵的公共分母整除原矩阵的公共分母。 -/
theorem mat_den_submatrix_dvd {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (f : Fin k → Fin m) : (A.submatrix f id).den ∣ A.den := by
  apply Matrix.den_dvd_iff.mpr
  intro i j
  exact mat_den_dvd A (f i) j

/-- 若每个元素的分母都整除 `N`，则矩阵的公共分母整除 `N`。 -/
theorem mat_den_dvd_of_entry {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) {N : ℕ}
    (h : ∀ i j, (A i j).den ∣ N) : A.den ∣ N :=
  Matrix.den_dvd_iff.mpr h


/-- 若 `a = z/c`、`b = w/c`（`c ≠ 0`、`w ≠ 0`，`z,w : ℤ`），则 `(a/b).den ∣ |w|`。
这把「两个同分母有理数之比」的分母归约到整数的分母。 -/
theorem den_dvd_of_ratio_int {a b c : ℚ} {z w : ℤ}
    (ha : a = (z : ℚ) / c) (hb : b = (w : ℚ) / c) (hc : c ≠ 0) (hw : w ≠ 0) :
    (a / b).den ∣ w.natAbs := by
  have h : a / b = (z : ℚ) / (w : ℚ) := by
    rw [ha, hb]
    field_simp
  rw [h]
  exact rat_div_den_dvd_int z w hw

/-- 同分母相除的化简：`(a/c)/(b/c) = a/b`。 -/
theorem div_div_div_cancel {a b c : ℚ} (hb : b ≠ 0) (hc : c ≠ 0) :
    (a / c) / (b / c) = a / b := by
  field_simp


/-- **结论 29 的第一项：`h(AN) ≤ 18n²L`.** 设 `A` 的矩阵位长 `≤ L`、
`N` 的矩阵位长 `≤ 16n²L`，且 `1 ≤ n ≤ L`。则 `bitLenMat (A*N) ≤ 18n²L`。 -/
theorem hAN_le_eighteen {n : ℕ} (A N : Matrix (Fin n) (Fin n) ℚ) {L : ℕ}
    (hA : bitLenMat A ≤ L) (hN : bitLenMat N ≤ 16 * n ^ 2 * L)
    (hn : n ≤ L) (hnpos : 1 ≤ n) (hL : 1 ≤ L) :
    bitLenMat (A * N) ≤ 18 * n ^ 2 * L := by
  have hnsize : n.size ≤ L := by
    rw [Nat.size_le]
    exact lt_of_le_of_lt hn (L.lt_two_pow_self)
  have hsq : 1 ≤ n ^ 2 := by
    have hpos : 0 < n := lt_of_lt_of_le (by decide : 0 < 1) hnpos
    exact Nat.succ_le_of_lt (pow_pos hpos 2)
  have hLle : L ≤ n ^ 2 * L := by
    calc L = 1 * L := (one_mul L).symm
      _ ≤ n ^ 2 * L := Nat.mul_le_mul_right L hsq
  have hbound : bitLenMat (A * N) ≤ L + 16 * n ^ 2 * L + n.size :=
    bitLenMat_mul_le_add A N hA hN (by omega)
  have hmid : 16 * n ^ 2 * L = 16 * (n ^ 2 * L) := by ring
  calc bitLenMat (A * N) ≤ L + 16 * n ^ 2 * L + n.size := hbound
    _ = L + 16 * (n ^ 2 * L) + n.size := by rw [hmid]
    _ ≤ (n ^ 2 * L) + 16 * (n ^ 2 * L) + (n ^ 2 * L) := by
        refine Nat.add_le_add (Nat.add_le_add hLle (le_refl _)) ?_
        exact le_trans hnsize hLle
    _ = 18 * (n ^ 2 * L) := by ring
    _ = 18 * n ^ 2 * L := by ring


/-- `L ≥ 4` 时 `L + 1 < 2^L`（用于 `(rank+1).size ≤ L`）。 -/
theorem succ_lt_two_pow {L : ℕ} (h : 4 ≤ L) : L + 1 < 2 ^ L := by
  induction L, h using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have h1 : k + 2 < 2 * (k + 2) := by omega
      have h2 : 2 * (k + 2) ≤ 2 * 2 ^ k :=
        Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt ih)
      have h3 : k + 2 < 2 * 2 ^ k := lt_of_lt_of_le h1 h2
      simpa [pow_succ, Nat.succ_eq_add_one, mul_comm] using h3


/-- `r ≤ n ≤ L`、`L ≥ 4` 时 `(r+1).size ≤ L`。 -/
theorem size_succ_le_of_le {r n L : ℕ} (hrank : r ≤ n) (hnL : n ≤ L) (hL4 : 4 ≤ L) :
    (r + 1).size ≤ L := by
  rw [Nat.size_le]
  calc r + 1 ≤ n + 1 := Nat.succ_le_succ hrank
    _ ≤ L + 1 := Nat.succ_le_succ hnL
    _ < 2 ^ L := succ_lt_two_pow hL4


/-- 结论 29 的多项式不等式：`2n(36n³L+18n²L+L+1)+1 ≤ 112n⁴L`（`n≥1`、`L≥4`）。 -/
theorem tauM_poly {n L : ℕ} (hn : 1 ≤ n) (hL4 : 4 ≤ L) :
    2 * n * (36 * n ^ 3 * L + 18 * n ^ 2 * L + L + 1) + 1 ≤ 112 * n ^ 4 * L := by
  have h36 : 36 * n ^ 3 * L ≤ 36 * n ^ 4 * L := by
    have h1 : n ^ 3 ≤ n ^ 4 := by
      calc n ^ 3 = n ^ 3 * 1 := (Nat.mul_one _).symm
        _ ≤ n ^ 3 * n := Nat.mul_le_mul_left _ hn
        _ = n ^ 4 := by ring
    calc 36 * n ^ 3 * L = 36 * (n ^ 3 * L) := by ring
      _ ≤ 36 * (n ^ 4 * L) := Nat.mul_le_mul_left 36 (Nat.mul_le_mul_right L h1)
      _ = 36 * n ^ 4 * L := by ring
  have hrest : 2 * n * L + 2 * n + 1 ≤ 4 * n ^ 4 * L := by
    rcases (by omega : n = 1 ∨ 2 ≤ n) with h1n | h2n
    · subst h1n
      omega
    · have hnp : n ≤ n ^ 4 := by
        have h : (n : ℤ) ≤ (n : ℤ) ^ 4 := by
          have hn1 : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
          nlinarith [sq_nonneg (n : ℤ), sq_nonneg ((n : ℤ) ^ 2 - 1)]
        exact_mod_cast h
      have h2n4 : 2 * n ≤ n ^ 4 := by
        have h : (2 : ℤ) * (n : ℤ) ≤ (n : ℤ) ^ 4 := by
          have hn2 : (2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast h2n
          nlinarith [sq_nonneg (n : ℤ), sq_nonneg ((n : ℤ) ^ 2 - 1)]
        exact_mod_cast h
      have hL1 : 1 ≤ L := by omega
      have h1 : 2 * n * L ≤ 2 * n ^ 4 * L :=
        Nat.mul_le_mul_right L (Nat.mul_le_mul_left 2 hnp)
      have h2 : 2 * n ≤ n ^ 4 * L := by
        calc 2 * n ≤ n ^ 4 := h2n4
          _ = n ^ 4 * 1 := (Nat.mul_one _).symm
          _ ≤ n ^ 4 * L := Nat.mul_le_mul_left _ hL1
      have h3 : 1 ≤ n ^ 4 * L := by
        have h1n4 : 1 ≤ n ^ 4 := by
          have h : (1 : ℤ) ≤ (n : ℤ) ^ 4 := by
            have hn1 : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
            nlinarith [sq_nonneg (n : ℤ)]
          exact_mod_cast h
        calc 1 ≤ n ^ 4 := h1n4
          _ = n ^ 4 * 1 := (Nat.mul_one _).symm
          _ ≤ n ^ 4 * L := Nat.mul_le_mul_left _ hL1
      calc 2 * n * L + 2 * n + 1 ≤ 2 * n ^ 4 * L + n ^ 4 * L + n ^ 4 * L :=
            Nat.add_le_add (Nat.add_le_add h1 h2) h3
        _ = 4 * n ^ 4 * L := by ring
  calc 2 * n * (36 * n ^ 3 * L + 18 * n ^ 2 * L + L + 1) + 1
      = 72 * n ^ 4 * L + 36 * n ^ 3 * L + (2 * n * L + 2 * n + 1) := by ring
    _ ≤ 72 * n ^ 4 * L + 36 * n ^ 4 * L + 4 * n ^ 4 * L :=
        Nat.add_le_add (Nat.add_le_add (le_refl _) h36) hrest
    _ = 112 * n ^ 4 * L := by ring

/-- **结论 29 的算术：`tauM M (18n²L) ≤ 112n⁴L`**（列数 `2n`、秩 `≤ n`、`n ≤ L`、`L ≥ 4`）。 -/
theorem tauM_eighteen_le {m n L : ℕ} (M : Matrix (Fin m) (Fin (2 * n)) ℚ)
    (hrank : M.rank ≤ n) (hn : 1 ≤ n) (hnL : n ≤ L) (hL4 : 4 ≤ L) :
    tauM M (18 * n ^ 2 * L) ≤ 112 * n ^ 4 * L := by
  unfold tauM
  have hsize : (M.rank + 1).size ≤ L := size_succ_le_of_le hrank hnL hL4
  have hbracket : (2 * n + 1) * (18 * n ^ 2 * L) + (M.rank + 1).size + 1
      ≤ 36 * n ^ 3 * L + 18 * n ^ 2 * L + L + 1 := by
    nlinarith
  have h1 : 2 * M.rank ≤ 2 * n := by omega
  have hprod := Nat.mul_le_mul h1 hbracket
  have hmain := tauM_poly hn hL4
  omega


/-- **结论 29 的 `h(D) ≤ 112n⁴L`.** 设输入矩阵 `M`（列数 `2n`、秩 `≤ n`、位长 `≤ 18n²L`），
则零化子 `D`（`ker D = row M`）的矩阵位长 `≤ 112n⁴L`。 -/
theorem hD_le_eighteen {m n L : ℕ} (M : Matrix (Fin m) (Fin (2 * n)) ℚ)
    (hM : bitLenMat M ≤ 18 * n ^ 2 * L) (hrank : M.rank ≤ n)
    (hn : 1 ≤ n) (hnL : n ≤ L) (hL4 : 4 ≤ L) :
    ∃ D : Matrix (Fin (2 * n - M.rank)) (Fin (2 * n)) ℚ,
      LinearMap.ker D.mulVecLin = rowSpace M ∧ bitLenMat D ≤ 112 * n ^ 4 * L := by
  obtain ⟨D, hker, _hentry, hbm⟩ := exists_annihilator_bounded M hM
  exact ⟨D, hker, le_trans hbm (tauM_eighteen_le M hrank hn hnL hL4)⟩


/-- **结论 29：`h(h⁰) ≤ 18n²L`**，`h⁰ = L₀ N`。 -/
theorem hh0_le_eighteen {n : ℕ} (L0 N : Matrix (Fin n) (Fin n) ℚ) {L : ℕ}
    (hL0 : bitLenMat L0 ≤ L) (hN : bitLenMat N ≤ 16 * n ^ 2 * L)
    (hn : n ≤ L) (hnpos : 1 ≤ n) (hL : 1 ≤ L) :
    bitLenMat (L0 * N) ≤ 18 * n ^ 2 * L :=
  hAN_le_eighteen L0 N hL0 hN hn hnpos hL

/-- **结论 29：`h(g⁰) ≤ 20n²L`**，`g⁰ = L₀ (A N)`。 -/
theorem hg0_le_twenty {n : ℕ} (L0 A N : Matrix (Fin n) (Fin n) ℚ) {L : ℕ}
    (hL0 : bitLenMat L0 ≤ L) (hA : bitLenMat A ≤ L)
    (hN : bitLenMat N ≤ 16 * n ^ 2 * L)
    (hn : n ≤ L) (hnpos : 1 ≤ n) (hL : 1 ≤ L) :
    bitLenMat (L0 * (A * N)) ≤ 20 * n ^ 2 * L := by
  have hnsize : n.size ≤ L := by
    rw [Nat.size_le]
    exact lt_of_le_of_lt hn L.lt_two_pow_self
  have hAN : bitLenMat (A * N) ≤ 18 * n ^ 2 * L :=
    hAN_le_eighteen A N hA hN hn hnpos hL
  have hmid : bitLenMat (L0 * (A * N)) ≤ L + 18 * n ^ 2 * L + n.size :=
    bitLenMat_mul_le_add L0 (A * N) hL0 hAN (by omega)
  have hsq : 1 ≤ n ^ 2 := by
    have hpos : 0 < n := lt_of_lt_of_le (by decide : 0 < 1) hnpos
    exact Nat.succ_le_of_lt (pow_pos hpos 2)
  have hLle : L ≤ n ^ 2 * L := by
    calc L = 1 * L := (one_mul L).symm
      _ ≤ n ^ 2 * L := Nat.mul_le_mul_right L hsq
  have hmid2 : 18 * n ^ 2 * L = 18 * (n ^ 2 * L) := by ring
  have hgoal : 20 * n ^ 2 * L = 20 * (n ^ 2 * L) := by ring
  calc bitLenMat (L0 * (A * N)) ≤ L + 18 * n ^ 2 * L + n.size := hmid
    _ = L + 18 * (n ^ 2 * L) + n.size := by rw [hmid2]
    _ ≤ (n ^ 2 * L) + 18 * (n ^ 2 * L) + (n ^ 2 * L) := by
        refine Nat.add_le_add (Nat.add_le_add hLle (le_refl _)) ?_
        exact le_trans hnsize hLle
    _ = 20 * (n ^ 2 * L) := by ring
    _ = 20 * n ^ 2 * L := by rw [hgoal]


/-- **结论 30 的 `h(X)`.** `X` 是 `H` 的子矩阵，故 `bitLenMat X ≤ bitLenMat H`；
若 `bitLenMat H ≤ L`，则 `bitLenMat X ≤ L`。 -/
theorem bitLenMat_submatrix_le_of_le {m n m' n' : ℕ} (H : Matrix (Fin m) (Fin n) ℚ)
    (f : Fin m' → Fin m) (g : Fin n' → Fin n) {L : ℕ} (hH : bitLenMat H ≤ L) :
    bitLenMat (H.submatrix f g) ≤ L :=
  le_trans (bitLenMat_submatrix_le H f g) hH


/-- **结论 30 的 `h(G) ≤ 20n²L`**：`G` 是 `H_A = L₀AN` 的子矩阵。 -/
theorem hG_le_twenty {m n m' n' : ℕ} (HA : Matrix (Fin m) (Fin n) ℚ)
    (f : Fin m' → Fin m) (g : Fin n' → Fin n) {L : ℕ}
    (hHA : bitLenMat HA ≤ 20 * n ^ 2 * L) :
    bitLenMat (HA.submatrix f g) ≤ 20 * n ^ 2 * L :=
  bitLenMat_submatrix_le_of_le HA f g hHA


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


/-- **结论 29 的 `h(M)`（矩阵级）**：`M = [N; AN]`，`h(N)≤16n²L`、`h(AN)≤18n²L` 时
`h(M) ≤ 68n²L`。注意论文写 `h(M)≤18n²L` 是按逐元素位长理解；矩阵级（公共分母）需要
`2(16+18)n²L`。 -/
theorem hM_le {n L : ℕ} (N AN : Matrix (Fin n) (Fin n) ℚ)
    (hN : bitLenMat N ≤ 16 * n ^ 2 * L) (hAN : bitLenMat AN ≤ 18 * n ^ 2 * L) :
    bitLenMat (vcat N AN) ≤ 68 * n ^ 2 * L := by
  have h := bitLenMat_vcat_le N AN hN hAN
  calc bitLenMat (vcat N AN) ≤ 2 * (16 * n ^ 2 * L + 18 * n ^ 2 * L) := h
    _ = 68 * n ^ 2 * L := by ring

end Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.CoefficientSize
