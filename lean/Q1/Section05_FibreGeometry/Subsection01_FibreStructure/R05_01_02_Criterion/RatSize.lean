import Mathlib

/-!
`Q1/Section05_FibreGeometry/Subsection01_FibreStructure/R05_01_02_Criterion/RatSize.lean`

结论 48 位长部分的工具：有理数的「分子/分母位长」`ratSize`，
以及自然数位长的加法/乘法界与有理数嵌入的基本界。
-/

namespace Q1.Section05_FibreGeometry.Subsection01_FibreStructure.Criterion

/-- 有理数的位长：分子绝对值与分母的二进制位长的较大者。 -/
noncomputable def ratSize (q : ℚ) : ℕ := max q.num.natAbs.size q.den.size

lemma nat_size_add_le (a b : ℕ) : (a + b).size ≤ max a.size b.size + 1 := by
  rw [Nat.size_le]
  set M := max a.size b.size
  have ha : a < 2 ^ M :=
    lt_of_lt_of_le (Nat.lt_size_self a) (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hb : b < 2 ^ M :=
    lt_of_lt_of_le (Nat.lt_size_self b) (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have h2 : 2 ^ M + 2 ^ M = 2 ^ (M + 1) := by rw [pow_succ]; ring
  omega

lemma nat_size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le]
  have ha : a < 2 ^ a.size := Nat.lt_size_self a
  have hb : b < 2 ^ b.size := Nat.lt_size_self b
  have h1 : a * b ≤ 2 ^ a.size * b := Nat.mul_le_mul_right b (Nat.le_of_lt ha)
  have h2 : 2 ^ a.size * b < 2 ^ a.size * 2 ^ b.size :=
    Nat.mul_lt_mul_of_pos_left hb (pow_pos (by decide) _)
  have h : a * b < 2 ^ a.size * 2 ^ b.size := lt_of_le_of_lt h1 h2
  rwa [← pow_add] at h

/-- 若 `q = Rat.divInt n d`（`d ≠ 0`），则 `ratSize q` 被未约分的分子/分母位长控制。 -/
theorem ratSize_le_of_divInt_nat {q : ℚ} {n : ℤ} {d : ℕ} (hd : d ≠ 0)
    (hq : q = Rat.divInt n (d : ℤ)) : ratSize q ≤ max n.natAbs.size d.size := by
  rw [hq]
  have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd
  have hnum_dvd : ((Rat.divInt n (d : ℤ)).num).natAbs ∣ n.natAbs :=
    Int.natAbs_dvd_natAbs.mpr (Rat.num_dvd n hd')
  have hden_dvd : (Rat.divInt n (d : ℤ)).den ∣ d := by
    have := Rat.den_dvd n (d : ℤ)
    exact_mod_cast this
  by_cases hn : n = 0
  · subst hn
    have hpos : 0 < d.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero hd)
    simp [ratSize]
    omega
  · have hnum_le : ((Rat.divInt n (d : ℤ)).num).natAbs ≤ n.natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hnum_dvd
    have hden_le : (Rat.divInt n (d : ℤ)).den ≤ d :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hden_dvd
    unfold ratSize
    exact max_le_max (Nat.size_le_size hnum_le) (Nat.size_le_size hden_le)

/-- 自然数嵌入的位长。 -/
theorem ratSize_natCast_le (n : ℕ) : ratSize (n : ℚ) ≤ max n.size 1 := by
  have h : (n : ℚ) = Rat.divInt (n : ℤ) 1 := Rat.intCast_eq_divInt (n : ℤ)
  simpa using ratSize_le_of_divInt_nat (q := (n : ℚ)) (n := (n : ℤ)) (d := 1)
    (by decide) h

/-- 整数嵌入的位长。 -/
theorem ratSize_intCast_le (z : ℤ) : ratSize (z : ℚ) ≤ max z.natAbs.size 1 := by
  have h : (z : ℚ) = Rat.divInt z 1 := Rat.intCast_eq_divInt z
  simpa using ratSize_le_of_divInt_nat (q := (z : ℚ)) (n := z) (d := 1) (by decide) h

end Q1.Section05_FibreGeometry.Subsection01_FibreStructure.Criterion
