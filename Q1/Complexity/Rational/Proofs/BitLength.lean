import Mathlib
import Q1.Complexity.InputEncoding.Main

/-!
# 有理数位长的乘法/加法估计

从旧归档的 `RationalBitLen` 工具迁移并适配到
`Q1.Complexity.InputEncoding` 的 `bitsInt` / `BitsRat` 定义。
本文件只提供证明依赖；02.05.01 的对外陈述在 `Statements.lean`。
-/

namespace Q1.Complexity.Rational

open Q1.Complexity.InputEncoding
open scoped BigOperators

theorem nat_size_le_size_of_dvd {a b : ℕ} (hb : 0 < b) (h : a ∣ b) : a.size ≤ b.size :=
  Nat.size_le_size (Nat.le_of_dvd hb h)

/-- Multiplicative subadditivity of the integer bit length. -/
theorem r_bitsInt_mul (z₁ z₂ : ℤ) :
    bitsInt (z₁ * z₂) ≤ bitsInt z₁ + bitsInt z₂ := by
  rw [bitsInt, Int.natAbs_mul]
  exact nat_size_mul_le _ _

/-- Additive bound for the integer bit length: one extra bit suffices. -/
theorem r_bitsInt_add (z₁ z₂ : ℤ) :
    bitsInt (z₁ + z₂) ≤ 1 + max (bitsInt z₁) (bitsInt z₂) := by
  have h := Int.natAbs_add_le z₁ z₂
  calc bitsInt (z₁ + z₂) = ((z₁ + z₂).natAbs).size := rfl
    _ ≤ (z₁.natAbs + z₂.natAbs).size := Nat.size_le_size h
    _ ≤ 1 + max z₁.natAbs.size z₂.natAbs.size := nat_size_add_le _ _
    _ = 1 + max (bitsInt z₁) (bitsInt z₂) := rfl

theorem r_bitsInt_sub (z₁ z₂ : ℤ) :
    bitsInt (z₁ - z₂) ≤ 1 + max (bitsInt z₁) (bitsInt z₂) := by
  simpa [sub_eq_add_neg, bitsInt_neg] using r_bitsInt_add z₁ (-z₂)

/-- The constant `1` in `r_bitsInt_add` cannot be lowered: `7 + 7 = 14` needs
`1 + max 3 3 = 4` bits, while `3` bits only reach `7`. -/
theorem r_bitsInt_add_sharp :
    bitsInt ((2 : ℤ) ^ 3 - 1 + ((2 : ℤ) ^ 3 - 1)) =
      1 + max (bitsInt ((2 : ℤ) ^ 3 - 1)) (bitsInt ((2 : ℤ) ^ 3 - 1)) := by
  decide

/-! ## 2.  Bit length of a rational -/

/-- Input bit length of a rational `q`: the maximum of the bit length of the
numerator and the bit size of the denominator.

**Convention.** `BitsRat 0 = 1` (the denominator `1` contributes one bit). -/

theorem bitsInt_num_le_BitsRat (q : ℚ) : bitsInt q.num ≤ BitsRat q :=
  le_max_left _ _

theorem nat_size_den_le_BitsRat (q : ℚ) : q.den.size ≤ BitsRat q :=
  le_max_right _ _

/-- The rational bit length is always positive (`q.den ≠ 0`). -/
theorem BitsRat_pos (q : ℚ) : 0 < BitsRat q :=
  lt_of_lt_of_le (Nat.size_pos.mpr q.den_pos) (nat_size_den_le_BitsRat q)

theorem BitsRat_ne_zero (q : ℚ) : BitsRat q ≠ 0 := (BitsRat_pos q).ne'

theorem BitsRat_zero : BitsRat 0 = 1 := by decide

/-- Bridge between the integer absolute value and its `natAbs`, over `ℚ`. -/
theorem int_natAbs_cast_abs (z : ℤ) : ((z.natAbs : ℕ) : ℚ) = |(z : ℚ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

/-- Magnitude bound for the rational bit length: `|q| < 2 ^ BitsRat q`. -/
theorem BitsRat_abs_lt (q : ℚ) : |q| < (2 : ℚ) ^ BitsRat q := by
  -- numerator part
  have hnum : |(q.num : ℚ)| < (2 : ℚ) ^ BitsRat q := by
    have hcast : |(q.num : ℚ)| = ((q.num.natAbs : ℕ) : ℚ) :=
      (int_natAbs_cast_abs q.num).symm
    rw [hcast]
    have h1 : ((q.num.natAbs : ℕ) : ℚ) < (2 : ℚ) ^ bitsInt q.num := by
      have h : q.num.natAbs < 2 ^ (q.num.natAbs).size := Nat.lt_size_self _
      have h' : ((q.num.natAbs : ℕ) : ℚ) < ((2 ^ (q.num.natAbs).size : ℕ) : ℚ) := by
        exact_mod_cast h
      simpa [bitsInt, Nat.cast_pow] using h'
    refine lt_of_lt_of_le h1 ?_
    have hmono : 2 ^ bitsInt q.num ≤ 2 ^ BitsRat q :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (bitsInt_num_le_BitsRat q)
    calc (2 : ℚ) ^ bitsInt q.num = ((2 ^ bitsInt q.num : ℕ) : ℚ) := by push_cast; ring
      _ ≤ ((2 ^ BitsRat q : ℕ) : ℚ) := by exact_mod_cast hmono
      _ = (2 : ℚ) ^ BitsRat q := by push_cast; ring
  -- combine with `q * q.den = q.num`
  have hden : (1 : ℚ) ≤ (q.den : ℚ) := by
    have h : (1 : ℕ) ≤ q.den := q.den_pos
    exact_mod_cast h
  have hmul : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
  have habs : |(q.num : ℚ)| = |q| * (q.den : ℚ) := by
    calc |(q.num : ℚ)| = |q * (q.den : ℚ)| := by rw [hmul]
      _ = |q| * |(q.den : ℚ)| := abs_mul q _
      _ = |q| * (q.den : ℚ) := by
            rw [abs_of_nonneg (Nat.cast_nonneg (α := ℚ) q.den)]
  have hle : |q| ≤ |q| * (q.den : ℚ) := by
    have h := mul_le_mul_of_nonneg_left hden (abs_nonneg q)
    simpa using h
  linarith [habs, hnum, hle]

/-- A reduced numerator of a product is `q₁.num * q₂.num` up to a positive integer
factor: reduction can only cancel common factors against the denominator. -/
theorem rat_mul_num_eq_mul (q₁ q₂ : ℚ) :
    ∃ T : ℕ, 0 < T ∧ (q₁ * q₂).num * (T : ℤ) = q₁.num * q₂.num := by
  obtain ⟨T, hT⟩ := Rat.mul_den_dvd q₁ q₂
  have hTpos : 0 < T := by
    rcases Nat.eq_zero_or_pos T with h | h
    · rw [h, Nat.mul_zero] at hT
      exact absurd hT (Nat.ne_of_gt (Nat.mul_pos q₁.den_pos q₂.den_pos))
    · exact h
  -- the "cleared" identity for a product, over `ℚ` and then over `ℤ`
  have hcast : (((q₁ * q₂).num * ((q₁.den * q₂.den : ℕ) : ℤ) : ℤ) : ℚ)
      = (((q₁.num * q₂.num) * ((q₁ * q₂).den : ℤ) : ℤ) : ℚ) := by
    push_cast
    rw [← Rat.mul_den_eq_num (q₁ * q₂), ← Rat.mul_den_eq_num q₁, ← Rat.mul_den_eq_num q₂]
    ring
  have hclear : (q₁ * q₂).num * ((q₁.den * q₂.den : ℕ) : ℤ)
      = (q₁.num * q₂.num) * ((q₁ * q₂).den : ℤ) :=
    Int.cast_injective hcast
  -- replace the denominator product by `(q₁ * q₂).den * T`
  have hDT : ((q₁.den * q₂.den : ℕ) : ℤ) = ((q₁ * q₂).den : ℤ) * (T : ℤ) := by
    rw [hT]; push_cast; ring
  have hX : ((q₁ * q₂).num * (T : ℤ)) * ((q₁ * q₂).den : ℤ)
      = (q₁.num * q₂.num) * ((q₁ * q₂).den : ℤ) := by
    have h := hclear
    rw [hDT] at h
    calc ((q₁ * q₂).num * (T : ℤ)) * ((q₁ * q₂).den : ℤ)
        = (q₁ * q₂).num * (((q₁ * q₂).den : ℤ) * (T : ℤ)) := by ring
      _ = (q₁.num * q₂.num) * ((q₁ * q₂).den : ℤ) := h
  exact ⟨T, hTpos, mul_right_cancel₀ (by exact_mod_cast (q₁ * q₂).den_ne_zero) hX⟩

/-- The numerator of a product divides the product of the numerators. -/
theorem rat_mul_num_dvd (q₁ q₂ : ℚ) : (q₁ * q₂).num ∣ q₁.num * q₂.num := by
  obtain ⟨T, -, hT⟩ := rat_mul_num_eq_mul q₁ q₂
  exact ⟨(T : ℤ), hT.symm⟩

/-- Absolute-value form of the divisibility, directly usable for bit lengths. -/
theorem rat_mul_num_natAbs_le (q₁ q₂ : ℚ) :
    (q₁ * q₂).num.natAbs ≤ (q₁.num * q₂.num).natAbs := by
  obtain ⟨T, hTpos, hT⟩ := rat_mul_num_eq_mul q₁ q₂
  have hnat : (q₁ * q₂).num.natAbs * T = (q₁.num * q₂.num).natAbs := by
    have h := congr_arg Int.natAbs hT
    rw [Int.natAbs_mul] at h
    simpa using h
  calc (q₁ * q₂).num.natAbs = (q₁ * q₂).num.natAbs * 1 := (Nat.mul_one _).symm
    _ ≤ (q₁ * q₂).num.natAbs * T := Nat.mul_le_mul_left _ hTpos
    _ = (q₁.num * q₂.num).natAbs := hnat

/-- Multiplicative growth of the rational bit length: additivity up to no loss. -/
theorem BitsRat_mul (q₁ q₂ : ℚ) :
    BitsRat (q₁ * q₂) ≤ BitsRat q₁ + BitsRat q₂ := by
  show max (bitsInt (q₁ * q₂).num) (q₁ * q₂).den.size ≤ BitsRat q₁ + BitsRat q₂
  refine max_le ?_ ?_
  · calc bitsInt ((q₁ * q₂).num) = ((q₁ * q₂).num.natAbs).size := rfl
      _ ≤ ((q₁.num * q₂.num).natAbs).size := Nat.size_le_size (rat_mul_num_natAbs_le q₁ q₂)
      _ = bitsInt (q₁.num * q₂.num) := rfl
      _ ≤ bitsInt q₁.num + bitsInt q₂.num := r_bitsInt_mul q₁.num q₂.num
      _ ≤ BitsRat q₁ + BitsRat q₂ :=
          Nat.add_le_add (bitsInt_num_le_BitsRat q₁) (bitsInt_num_le_BitsRat q₂)
  · calc (q₁ * q₂).den.size ≤ (q₁.den * q₂.den).size :=
          nat_size_le_size_of_dvd (Nat.mul_pos q₁.den_pos q₂.den_pos) (Rat.mul_den_dvd q₁ q₂)
      _ ≤ q₁.den.size + q₂.den.size := nat_size_mul_le q₁.den q₂.den
      _ ≤ BitsRat q₁ + BitsRat q₂ :=
          Nat.add_le_add (nat_size_den_le_BitsRat q₁) (nat_size_den_le_BitsRat q₂)

/-! ## 3.  Entry bounds for the cleared matrix `A.num` -/



theorem bitsInt_natCast (n : ℕ) : bitsInt (n : ℤ) = n.size := by
  simp [bitsInt]

/-- **Numerator bound for a sum.**  The numerator of `q₁ + q₂`, in its reduced
form, is dominated in absolute value by the naive numerator
`q₁.num * q₂.den + q₂.num * q₁.den`: reduction only divides the numerator by
`gcd (q₁.num * q₂.den + q₂.num * q₁.den) (q₁.den * q₂.den)`.

Both the value and the sign are irrelevant for the bit length, so the statement
is phrased for `Int.natAbs`. -/
theorem rat_add_num_natAbs_le (q₁ q₂ : ℚ) :
    (q₁ + q₂).num.natAbs ≤ (q₁.num * (q₂.den : ℤ) + q₂.num * (q₁.den : ℤ)).natAbs := by
  rw [Rat.num_add]
  set N : ℤ := q₁.num * (q₂.den : ℤ) + q₂.num * (q₁.den : ℤ) with hN
  set D : ℕ := q₁.den * q₂.den with hD
  set g : ℕ := N.natAbs.gcd D with hg
  have hDpos : 0 < D := by
    rw [hD]
    exact Nat.mul_pos q₁.den_pos q₂.den_pos
  have hgpos : 0 < g := by
    rw [hg]
    exact Nat.gcd_pos_of_pos_right N.natAbs hDpos
  -- the gcd divides the naive numerator, so the division is exact
  have hgdvd : (g : ℤ) ∣ N := by
    rw [hg]
    exact Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left N.natAbs D)
  have hcancel : N / (g : ℤ) * (g : ℤ) = N := Int.ediv_mul_cancel hgdvd
  have hnat : N.natAbs = g * (N / (g : ℤ)).natAbs := by
    conv_lhs => rw [← hcancel]
    rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_comm]
  calc (N / (g : ℤ)).natAbs = 1 * (N / (g : ℤ)).natAbs := (one_mul _).symm
    _ ≤ g * (N / (g : ℤ)).natAbs := Nat.mul_le_mul_right _ hgpos
    _ = N.natAbs := hnat.symm

/-- **Denominator bound for a sum.**  The reduced denominator of `q₁ + q₂` is at
most the product of the denominators, since `(q₁ + q₂).den ∣ q₁.den * q₂.den`. -/
theorem rat_add_den_le (q₁ q₂ : ℚ) : (q₁ + q₂).den ≤ q₁.den * q₂.den := by
  rw [Rat.den_add]
  exact Nat.div_le_self _ _

/-- **Additive growth of the rational bit length**, with one extra bit for the
carry: `BitsRat (q₁ + q₂) ≤ 1 + BitsRat q₁ + BitsRat q₂`.

The extra `1` is exactly the `1` of `r_bitsInt_add`; the denominator needs no
extra bit, but the numerator and denominator estimates are combined by `max`. -/
theorem BitsRat_add (q₁ q₂ : ℚ) :
    BitsRat (q₁ + q₂) ≤ 1 + BitsRat q₁ + BitsRat q₂ := by
  have hnum : bitsInt (q₁ + q₂).num ≤ 1 + BitsRat q₁ + BitsRat q₂ := by
    have h1 : bitsInt (q₁ + q₂).num
        ≤ bitsInt (q₁.num * (q₂.den : ℤ) + q₂.num * (q₁.den : ℤ)) := by
      calc bitsInt (q₁ + q₂).num = ((q₁ + q₂).num.natAbs).size := rfl
        _ ≤ ((q₁.num * (q₂.den : ℤ) + q₂.num * (q₁.den : ℤ)).natAbs).size :=
            Nat.size_le_size (rat_add_num_natAbs_le q₁ q₂)
        _ = bitsInt (q₁.num * (q₂.den : ℤ) + q₂.num * (q₁.den : ℤ)) := rfl
    have h2 : bitsInt (q₁.num * (q₂.den : ℤ) + q₂.num * (q₁.den : ℤ))
        ≤ 1 + (BitsRat q₁ + BitsRat q₂) := by
      have hmax : max (bitsInt (q₁.num * (q₂.den : ℤ)))
          (bitsInt (q₂.num * (q₁.den : ℤ))) ≤ BitsRat q₁ + BitsRat q₂ := by
        refine max_le ?_ ?_
        · calc bitsInt (q₁.num * (q₂.den : ℤ))
              ≤ bitsInt q₁.num + bitsInt (q₂.den : ℤ) := r_bitsInt_mul _ _
            _ = bitsInt q₁.num + q₂.den.size := by rw [bitsInt_natCast]
            _ ≤ BitsRat q₁ + BitsRat q₂ :=
                Nat.add_le_add (bitsInt_num_le_BitsRat q₁) (nat_size_den_le_BitsRat q₂)
        · calc bitsInt (q₂.num * (q₁.den : ℤ))
              ≤ bitsInt q₂.num + bitsInt (q₁.den : ℤ) := r_bitsInt_mul _ _
            _ = bitsInt q₂.num + q₁.den.size := by rw [bitsInt_natCast]
            _ ≤ BitsRat q₂ + BitsRat q₁ :=
                Nat.add_le_add (bitsInt_num_le_BitsRat q₂) (nat_size_den_le_BitsRat q₁)
            _ = BitsRat q₁ + BitsRat q₂ := Nat.add_comm _ _
      calc bitsInt (q₁.num * (q₂.den : ℤ) + q₂.num * (q₁.den : ℤ))
          ≤ 1 + max (bitsInt (q₁.num * (q₂.den : ℤ)))
              (bitsInt (q₂.num * (q₁.den : ℤ))) := r_bitsInt_add _ _
        _ ≤ 1 + (BitsRat q₁ + BitsRat q₂) := Nat.add_le_add_left hmax 1
    omega
  have hden : (q₁ + q₂).den.size ≤ 1 + BitsRat q₁ + BitsRat q₂ := by
    have h1 : (q₁ + q₂).den.size ≤ (q₁.den * q₂.den).size :=
      Nat.size_le_size (rat_add_den_le q₁ q₂)
    have h2 : (q₁.den * q₂.den).size ≤ q₁.den.size + q₂.den.size := nat_size_mul_le _ _
    have h3 : q₁.den.size + q₂.den.size ≤ BitsRat q₁ + BitsRat q₂ :=
      Nat.add_le_add (nat_size_den_le_BitsRat q₁) (nat_size_den_le_BitsRat q₂)
    omega
  show max (bitsInt (q₁ + q₂).num) (q₁ + q₂).den.size ≤ 1 + BitsRat q₁ + BitsRat q₂
  exact max_le hnum hden

theorem nat_size_prod_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) (hs : s.Nonempty) :
    (s.prod f).size ≤ s.sum (fun x => (f x).size) := by
  classical
  revert hs
  refine Finset.induction_on s ?_ ?_
  · intro hs
    exact absurd hs Finset.not_nonempty_empty
  · intro a t ha ih ht
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    rcases Finset.eq_empty_or_nonempty t with rfl | ht'
    · simp
    · exact (nat_size_mul_le (f a) (t.prod f)).trans (Nat.add_le_add_left (ih ht') _)


end Q1.Complexity.Rational
