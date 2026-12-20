import Mathlib

/-!
`Q1/Section05_FibreGeometry/Subsection01_FibreStructure/R05_01_02_Criterion/RatSize.lean`

结论 48 位长部分的工具：有理数的「分子/分母位长」`ratSize`，
以及加法、乘法、求和、嵌入与仿射见证的位长界。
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

/-- 加法：位长可加（带常数余量）。 -/
theorem ratSize_add_le (q r : ℚ) : ratSize (q + r) ≤ ratSize q + ratSize r + 2 := by
  have hq : q + r = Rat.divInt (q.num * (r.den : ℤ) + (q.den : ℤ) * r.num)
      ((q.den * r.den : ℕ) : ℤ) := by
    simpa using Rat.add_num_den q r
  have hbase := ratSize_le_of_divInt_nat (q := q + r)
    (n := q.num * (r.den : ℤ) + (q.den : ℤ) * r.num)
    (d := q.den * r.den) (Nat.mul_ne_zero q.den_ne_zero r.den_ne_zero) hq
  have hNle : (q.num * (r.den : ℤ) + (q.den : ℤ) * r.num).natAbs ≤
      q.num.natAbs * r.den + q.den * r.num.natAbs := by
    calc
      _ ≤ (q.num * (r.den : ℤ)).natAbs + ((q.den : ℤ) * r.num).natAbs :=
        Int.natAbs_add_le _ _
      _ = q.num.natAbs * r.den + q.den * r.num.natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_mul]
        simp
  have hNsize : (q.num * (r.den : ℤ) + (q.den : ℤ) * r.num).natAbs.size ≤
      ratSize q + ratSize r + 1 := by
    have h₁ : (q.num * (r.den : ℤ) + (q.den : ℤ) * r.num).natAbs.size ≤
        (q.num.natAbs * r.den + q.den * r.num.natAbs).size := Nat.size_le_size hNle
    have h₂ : (q.num.natAbs * r.den + q.den * r.num.natAbs).size ≤
        max (q.num.natAbs * r.den).size (q.den * r.num.natAbs).size + 1 :=
      nat_size_add_le _ _
    have h₃ : (q.num.natAbs * r.den).size ≤ q.num.natAbs.size + r.den.size :=
      nat_size_mul_le _ _
    have h₄ : (q.den * r.num.natAbs).size ≤ q.den.size + r.num.natAbs.size :=
      nat_size_mul_le _ _
    have hq₁ : q.num.natAbs.size ≤ ratSize q := le_max_left _ _
    have hq₂ : q.den.size ≤ ratSize q := le_max_right _ _
    have hr₁ : r.num.natAbs.size ≤ ratSize r := le_max_left _ _
    have hr₂ : r.den.size ≤ ratSize r := le_max_right _ _
    omega
  have hDsize : (q.den * r.den).size ≤ ratSize q + ratSize r := by
    have := nat_size_mul_le q.den r.den
    have hq₂ : q.den.size ≤ ratSize q := le_max_right _ _
    have hr₂ : r.den.size ≤ ratSize r := le_max_right _ _
    omega
  exact hbase.trans (by omega)

/-- 乘法：位长可加（带常数余量）。 -/
theorem ratSize_mul_le (q r : ℚ) : ratSize (q * r) ≤ ratSize q + ratSize r + 1 := by
  have hq : q * r = Rat.divInt (q.num * r.num) ((q.den * r.den : ℕ) : ℤ) := by
    rw [Rat.mul_eq_mkRat, Rat.mkRat_eq_divInt]
  have hbase := ratSize_le_of_divInt_nat (q := q * r)
    (n := q.num * r.num) (d := q.den * r.den)
    (Nat.mul_ne_zero q.den_ne_zero r.den_ne_zero) hq
  have hN : (q.num * r.num).natAbs.size ≤ ratSize q + ratSize r := by
    rw [Int.natAbs_mul]
    have := nat_size_mul_le q.num.natAbs r.num.natAbs
    have hq₁ : q.num.natAbs.size ≤ ratSize q := le_max_left _ _
    have hr₁ : r.num.natAbs.size ≤ ratSize r := le_max_left _ _
    omega
  have hD : (q.den * r.den).size ≤ ratSize q + ratSize r := by
    have := nat_size_mul_le q.den r.den
    have hq₂ : q.den.size ≤ ratSize q := le_max_right _ _
    have hr₂ : r.den.size ≤ ratSize r := le_max_right _ _
    omega
  exact hbase.trans (by omega)

/-- 求和：位长按项数与每项位长线性增长。 -/
theorem ratSize_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℚ) :
    ratSize (∑ i ∈ s, f i) ≤ (∑ i ∈ s, ratSize (f i)) + 2 * s.card + 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp [ratSize]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h := ratSize_add_le (f a) (∑ i ∈ s, f i)
    omega

/-- 坐标上界 `n ≤ δ` 时自然数嵌入的位长。 -/
theorem ratSize_natCast_le_of_le {n δ : ℕ} (h : n ≤ δ) : ratSize (n : ℚ) ≤ δ.size + 1 := by
  have h₁ := ratSize_natCast_le n
  have h₂ : n.size ≤ δ.size := Nat.size_le_size h
  omega

/-- 单项 `m • c` 的位长（`m ≤ δ`）。 -/
theorem ratSize_natCast_mul_le {c : ℚ} {m δ L : ℕ} (hc : ratSize c ≤ L) (hm : m ≤ δ) :
    ratSize ((m : ℚ) * c) ≤ L + δ.size + 3 := by
  have h₁ := ratSize_mul_le (m : ℚ) c
  have h₂ := ratSize_natCast_le_of_le hm
  omega

/-- 仿射组合 `∑ m_r c_r` 的位长。 -/
theorem ratSize_sum_natCast_mul_le {σ : Type*} [Fintype σ]
    (c : σ → ℚ) (m : σ → ℕ) {δ L : ℕ}
    (hc : ∀ r, ratSize (c r) ≤ L) (hm : ∀ r, m r ≤ δ) :
    ratSize (∑ r, (m r : ℚ) * c r) ≤
      Fintype.card σ * (L + δ.size + 3) + 2 * Fintype.card σ + 1 := by
  classical
  have hsum := ratSize_sum_le (Finset.univ : Finset σ) (fun r => (m r : ℚ) * c r)
  have hterm : ∀ r ∈ (Finset.univ : Finset σ),
      ratSize ((m r : ℚ) * c r) ≤ L + δ.size + 3 :=
    fun r _ => ratSize_natCast_mul_le (hc r) (hm r)
  have hle : (Finset.univ : Finset σ).sum (fun r => ratSize ((m r : ℚ) * c r)) ≤
      Fintype.card σ * (L + δ.size + 3) := by
    calc (Finset.univ : Finset σ).sum (fun r => ratSize ((m r : ℚ) * c r))
        ≤ (Finset.univ : Finset σ).sum (fun _ => L + δ.size + 3) :=
          Finset.sum_le_sum hterm
      _ = Fintype.card σ * (L + δ.size + 3) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [Finset.card_univ] at hsum
  omega

/-- **仿射见证的逐元素位长界.** `b + ∑ m_r c_r` 的位长由输入位长 `L`、
坐标上界 `δ` 与变量个数线性控制。 -/
theorem ratSize_affine_le {σ : Type*} [Fintype σ]
    (b : ℚ) (c : σ → ℚ) (m : σ → ℕ) {δ L : ℕ}
    (hb : ratSize b ≤ L) (hc : ∀ r, ratSize (c r) ≤ L) (hm : ∀ r, m r ≤ δ) :
    ratSize (b + ∑ r, (m r : ℚ) * c r) ≤
      L + (Fintype.card σ * (L + δ.size + 3) + 2 * Fintype.card σ + 1) + 2 := by
  have h₁ := ratSize_add_le b (∑ r, (m r : ℚ) * c r)
  have h₂ := ratSize_sum_natCast_mul_le c m hc hm
  omega

end Q1.Section05_FibreGeometry.Subsection01_FibreStructure.Criterion
